module

public import Arithmetic.CoreLib.ModP.InPolarOfRV

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP.NSAux16
open MetricCone Convexity

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Convexity X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem zeroZero2 (h : ZeroMemSmulGeZero 𝒦) : ZeroZero 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem bigSum_empty_eq_zero (u : σ → X) : bigSum ∅ u = 0 := by simp [bigSum]
theorem bigSum_eq_bigSum4 (h : ∀ i ∈ s, u i = v i) : bigSum s u = bigSum s v := by
  rw [bigSum, bigSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_bigSum_eq_bigSum_eq_gt_smul (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • bigSum s u = bigSum s fun i => c • u i := by
  rw [bigSum, bigSum]
  induction s.toList with
  | nil => exact MetricCone.smul_zero_eq_zero c
  | cons a l ih => exact (smul_eq_smul c _ _).trans (congrArg _ ih)

theorem eq532 (h : ZeroMemSmulGeZero 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.eq520 hx hy (h.box _ hz _ hw), ← h.eq520 hy hz hw, eq70 y z, h.eq520 hz hy hw,
    ← h.eq520 hx hz (h.box _ hy _ hw)]

theorem bigSum_eq_bigSum_eq_gt (h : ZeroMemSmulGeZero 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (fn94 : ∀ i ∈ s, v i ∈ 𝒦) :
    (bigSum s fun i => u i ⊞₂ v i) = bigSum s u ⊞₂ bigSum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => fn94 i (Finset.mem_insert_of_mem hi)
    rw [bigSum_insert_eq_bigSum h ha fun i hi => h.box _ (hu i hi) _ (fn94 i hi), bigSum_insert_eq_bigSum h ha hu, bigSum_insert_eq_bigSum h ha fn94,
      ih hu' hv', eq532 h (hu a (by simp)) (fn94 a (by simp)) ((zeroZero2 h).bigSum hu') ((zeroZero2 h).bigSum hv')]

theorem bigSum_eq_gt_eq_card_ge_zero (h : ZeroMemSmulGeZero 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (bigSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [bigSum_insert_eq_bigSum h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← smul_eq_add_smul5, one_smul]

theorem inner__bigSum_eq_sum (h : ZeroMemSmulGeZero 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    inner_ z (bigSum s u) = ∑ i ∈ s, inner_ z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [bigSum_insert_eq_bigSum h ha hu, h.add _ (hu a (by simp)) _ ((zeroZero2 h).bigSum hu') _ hz, ih hu', Finset.sum_insert ha]

theorem bigSum_map_eq_bigSum_eq_gt (h : ZeroMemSmulGeZero 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    bigSum (t.map f) u = bigSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, bigSum_insert_eq_bigSum h (by simpa using ha) (by simpa using hu), bigSum_insert_eq_bigSum h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem bigSum_range_add_one_eq_bigSum_range (h : ZeroMemSmulGeZero 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    bigSum (Finset.range (n + 1)) u = bigSum (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, bigSum_insert_eq_bigSum h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    eq70]
theorem bigSum_range_add_one (h : ZeroMemSmulGeZero 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    bigSum (Finset.range (n + 1)) u = u 0 ⊞₂ bigSum (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', bigSum_insert_eq_bigSum h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    bigSum_map_eq_bigSum_eq_gt h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem bigSum_range_eq_bigSum_univ_fin_eq (h : ZeroMemSmulGeZero 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    bigSum (Finset.range n) u = bigSum Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, bigSum_map_eq_bigSum_eq_gt h _ fun i _ => hu _ i.2]
  rfl
theorem bigSum_range_eq_bigSum (h : ZeroMemSmulGeZero 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : bigSum (Finset.range n) u = bigSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [bigSum_range_add_one_eq_bigSum_range h mem, h0 n hj n.lt_succ_self, zero_eq, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem zeroZero_abs_struct {n n' : X} (h : n ⊞₂ n' = 0) : ZeroZero {z | Struct39 n n' z} :=
  ⟨struct_zero3 n n', fun c _ hx => Struct39.smul hx c, fun _ hx _ hy => Struct39.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense]
theorem struct_bigSum {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (opposite2 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, Struct39 (n i) (n' i) (n l) ∧ Struct39 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, InPolar (n i) ∧ ExistsSupportedInDef (n i)) (hn' : ∀ i ∈ s, InPolar (n' i) ∧ ExistsSupportedInDef (n' i)) :
    bigSum s n ⊞₂ bigSum s n' = 0 ∧ InPolar (bigSum s n) ∧ InPolar (bigSum s n') ∧
      ∀ z, (∀ i ∈ s, Struct39 (n i) (n' i) z) → Struct39 (bigSum s n) (bigSum s n') z := by
  simp only [← Finset.mem_toList] at opposite2 comm hn hn' ⊢
  unfold bigSum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, Struct39 (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        Struct39 (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ InPolar ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      InPolar ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, Struct39 (n i) (n' i) z) →
        Struct39 ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨struct_zero3 _ _, struct_zero3 _ _⟩, zero_eq _, fun q _ => (inner__zero_eq_zero4 q).le,
      fun q _ => (inner__zero_eq_zero4 q).le, fun z _ => by simp [Struct39]⟩
  | cons a l ih =>
    obtain ⟨aux25, aux482, inPolar, inPolar2, pred5⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := aux447 (opposite2 a ha) aux482 (aux25 a ha).1 (aux25 a ha).2
    have shift := fun {x : W.M.F} (hx : InPolar x) (k : Struct39 (n a) (n' a) x) =>
      inPolar_smul_and_inPolar (opposite2 a ha) (hn a ha) (hn' a ha) hx ((RFiltration.Opposite.eq_pred_iff (opposite2 a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨Struct39.box (opposite2 i hi) (comm i hi a ha).1 (aux25 i hi).1,
      Struct39.box (opposite2 i hi) (comm i hi a ha).2 (aux25 i hi).2⟩, ?_⟩
    rw [eq70 (n a), eq70 (n' a)]
    exact ⟨sum, (shift inPolar (aux25 a ha).1).1, (shift inPolar2 (aux25 a ha).2).2, fun z hz => both z (hz a ha) (pred5 z hz)⟩

variable {Γ Δ : Type} {Z : Omega → Γ} {Z' : Omega → Δ}
omit [W.IsDense] in
theorem inPolar_zero : InPolar (0 : W.M.F) := fun q _ => (inner__zero_eq_zero4 q).le
theorem inner__eq_inner_5 (h : Indep Z Z') {x y u : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x) (hy : DependsOnRV Z' y) (hu : DependsOnRV Z' u) :
    inner_ (x ⊞₂ y) u = inner_ y u := by
  simpa using (dist_pow_eq_dist4 h hN inPolar_zero (by simpa using hN) hx (zeroZero_abs_dependsOnRV_and Z).1.zero hy hu).2.1
theorem smul_pow_eq_smul_pow (h : Indep Z Z') {x y y' : W.M.F} (hN : InPolar x) (hx : DependsOnRV Z x) (hy : DependsOnRV Z' y) (hy' : DependsOnRV Z' y')
    (a b : ℝ≥0) : inner_ (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * nrm x ^ 2 + inner_ y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (dist_pow_eq_dist4 h (hN.smul a) (hN.smul b) (smul_eq_add_smul5 a b x ▸ hN.smul _) ((zeroZero_abs_dependsOnRV_and Z).1.smul a _ hx)
    ((zeroZero_abs_dependsOnRV_and Z).1.smul b _ hx) hy hy').2
  rwa [inner__smul_eq_inner_, inner__eq_nrm_pow2, smul_eq_add_smul5] at this
theorem aux493 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : InPolar F) (hF : DependsOnRV Z F) (d4 : DependsOnRV Z' Ξ) (hx : DependsOnRV Z' x)
    (hy : DependsOnRV Z' y) (c : ℝ≥0) (hn : Eq7 Ξ x y) : Eq7 (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (zeroZero_abs_dependsOnRV_and (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, DependsOnRV Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [smul_eq_smul, ← mul_smul, ← (smul_pow_eq_smul_pow h hN hF hz (cone.smul t _ d4) 1 (t * c)).2, one_smul]
  rw [Eq7, iInfGeZero, ← hn, iInfGeZero]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (dist_eq_dist_and_eq h (hN.smul _) ((zeroZero_abs_dependsOnRV_and Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ d4))
    (cone.box _ hy _ (cone.smul t _ d4))).1

end CoreLib.ModP.NSAux16
