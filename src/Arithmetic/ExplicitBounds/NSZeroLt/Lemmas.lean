import Arithmetic.ExplicitBounds.Zero.Lemmas7
import Arithmetic.ExplicitBounds.NSAddCardAdd.InlTheoremFin
import Arithmetic.ExplicitBounds.FintypeDecidable3

open scoped BigOperators
noncomputable section

namespace ExplicitBounds2.NS393.NSZeroLt
open Arithmetic2 CoreLib CoreLib.JetTheory.Jet MvPolynomial

set_option maxHeartbeats 4000000 in
private theorem zeroLt23 {G : ℕ → ℕ}
    (hc : ∀ d N n k a a' κ E : ℕ, d * (E + E * N + κ * a') ≤ G (d + N + n + k + a + a' + κ + E))
    (h6 : ∀ d N n k a a' κ E s addMulAddAddMulAddAdd : ℕ,
      addMulAddAddMulAddAdd ≤ (d + a' + (d * (E + E * N) + κ + 1) + s + 2) ^ 4 →
      1 + d * (E + k) + (2 * E * (N + 1) + a + k + E + d * (E + k + 1)) +
        d * (k + (E * N + κ * a' + k) + E) + addMulAddAddMulAddAdd ≤ G (d + N + n + k + a + a' + κ + E + s)) :
    NSAddCardAdd.ZeroLtImp2 G := by
  intro d N n k a a' κ E hn
  refine ⟨d * (E + E * N + κ * a'), hc d N n k a a' κ E, fun Γ k' hk' => ?_⟩
  obtain ⟨addMulAddAddMulAddAdd, h8, hD⟩ :=
    NS393.Zero4.finImp_eq_gt_add d a' (d * (E + E * N) + κ + 1) (fun i => Γ i)
  rw [Fin.sum_univ_eq_sum_range (fun j => Γ j) d] at h8
  have hk₀ := (h6 d N n k a a' κ E _ addMulAddAddMulAddAdd h8).trans hk'
  clear hk'
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden x2 hsurj hτ x3 h9 h10 hγ
    x hx
  obtain ⟨-, -, -, x4, -⟩ := factPrime118 p K (m + 1)
  have h11 : 1 ≤ k' := by omega
  have h14 : k ≤ k' := by omega
  have h8 : (addMulAddAddMulAddAdd : ℝ) ≤ k' := by exact_mod_cast (show addMulAddAddMulAddAdd ≤ k' by omega)
  have hA1 : (d : ℝ) * (E + k) ≤ k' := by exact_mod_cast (show d * (E + k) ≤ k' by omega)
  have hA2 : (2 * E * (N + 1) + a + k + E + d * (E + k + 1) : ℝ) ≤ k' := by
    exact_mod_cast (show 2 * E * (N + 1) + a + k + E + d * (E + k + 1) ≤ k' by omega)
  have h15 : (d * (k + (E * N + κ * a' + k) + E) + addMulAddAddMulAddAdd : ℝ) ≤ k' := by
    exact_mod_cast (show d * (k + (E * N + κ * a' + k) + E) + addMulAddAddMulAddAdd ≤ k' by omega)
  have h16 : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have h17 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h18 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h19 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h20 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have h22 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
  have h24 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  have h25 : 0 ≤ t := (h24 (.inr (.inl 0))).trans (hτ _).2
  have hs₀ : (0 : ℝ) ≤ d * (k + (E * N + κ * a' + k) + E) := by positivity
  unfold NSDominates.FieldCharImpAlgOfSize.ExistsSubmoduleLe at h9
  choose 𝒳 x5 x6 hloc form x7 x8 x9 using h9
  set τ' := fun q : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => τ q.1 with hτ'
  set U : ℕ → Unit → Alg K (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) := fun j _ =>
    (∏ i, inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
        (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
      (if j = 0 then 1 else Γ (j - 1)) with hU
  set x10 := relSpan p K (m + 1) k' (NSAddCardAdd.NSEqGtInl.eval₂MapEq p K (m + 1) den num e u a E
      mon) with x11
  set Z := fun j => null p K (m + 1) k' (NSAddCardAdd.NSEqGtInl.eval₂MapEq p K
      (m + 1) den num e u a E mon) τ' γ U j with eqGt5
  have hx' : ∀ Q ∈ Z (d + 1), ev K
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) x Q = 0 := hx
  set x12 := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (X (.inr (.inl 1), i)) with h26
  set x13 := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (X (.inr (.inl 0), i)) with x14
  set x15 := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (X (.inr (.inl 2), i)) with h27
  set field54 := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (X (.inr (.inl 3), i)) with h28
  set ub := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (X (.inl (.inl u), i)) with x16
  set x17 := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
    (rename (fun l => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl l))
        (map (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusCompConstantCoeff K m) (den i))) with h29
  set x18 := fun i : Fin d => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
    (rename (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl (e s)))
        (form i)) with x19
  set P := fun i : Fin d => NSEq.eqGt10 p K (m + 1)
      (NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) (α := α) (β := β) i) with hP
  set V := fun i : Fin d => (𝒳 i).map (P i).toLinearMap with hV
  have h30 : U 0 () = ∏ i, x15 i := by simp only [hU, h27, ↓reduceIte, pow_one]
  have hUs : ∀ j, U (j + 1) () = (∏ i, field54 i) ^ Γ j := fun j => by
    simp only [hU, h28, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  have hX1 : ∀ (l : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) (i : Fin d),
      inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
              (X (l, i)) ∈ wtLE p _ K 1 1 :=
    fun l i => NSDominates.FieldCharImpAlgOfSize.inclOf_eq_gt_add_one_mem_wtLE3 m 1 (l, i) zero_le_one
  have h33 : ∀ (l : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ) (i : Fin d),
      inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K (X (l, i)) ∈ wtLE p _ K τ'
              (τ l) :=
    fun l i => NSDominates.FieldCharImpAlgOfSize.inclOf_eq_gt_add_one_mem_wtLE3 m τ' (l, i) (h24 l)
  have h34 : ∀ i, x17 i ∈ wtLE p
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 N := fun i => by
    refine NSEq.wtLE_dep_le_wtLE ?_ (NSDominates.FieldCharImpAlgOfSize.inclOf_eq_gt_add_one_mem_wtLE4 m
      (rename (fun l => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl l))
          (map (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusCompConstantCoeff K m) (den i))) 1 1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun l => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((NSDominates.FieldCharImpAlgOfSize.map_totalDegree_le_totalDegree (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusCompConstantCoeff K m) (den i)).trans (hden i))
    rw [one_mul]
    exact_mod_cast h1
  have h35 : ∀ i, x17 i ∈ wtLE p
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ' (t * N) :=
      fun i => by
    refine NSEq.wtLE_dep_le_wtLE ?_ (NSDominates.FieldCharImpAlgOfSize.inclOf_eq_gt_add_one_mem_wtLE4 m
      (rename (fun l => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl l))
          (map (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusCompConstantCoeff K m) (den i))) τ' t h25 fun l
          _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun l => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) (β := β) i (Sum.inl l)) _).trans
      ((NSDominates.FieldCharImpAlgOfSize.map_totalDegree_le_totalDegree (NSDominates.FieldCharImpAlgOfSize.iterateFrobeniusCompConstantCoeff K m) (den i)).trans (hden i))
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) h25
  have h36 : ∀ i, x18 i ∈ wtLE p
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 κ := fun i => by
    refine NSEq.wtLE_dep_le_wtLE ?_ (NSDominates.FieldCharImpAlgOfSize.inclOf_eq_gt_add_one_mem_wtLE4 m
      (rename (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl (e s))) (form i)) 1
          1 zero_le_one
      fun _ _ => le_rfl)
    have h1 := (totalDegree_rename_le
        (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (x8 i).totalDegree_le
    rw [one_mul]
    exact_mod_cast h1
  have h37 : ∀ i, x18 i ∈ wtLE p
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ' (t * κ) :=
      fun i => by
    refine NSEq.wtLE_dep_le_wtLE ?_ (NSDominates.FieldCharImpAlgOfSize.inclOf_eq_gt_add_one_mem_wtLE4 m
      (rename (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl (e s))) (form i))
          τ' t h25 fun l _ => (hτ l.1).2)
    have h1 := (totalDegree_rename_le
        (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) (β := β) i (Sum.inl (e s))) _).trans
      (x8 i).totalDegree_le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h1) h25
  have hR1 : ∀ i, x12 i - x13 i * x17 i ∈ x10 :=
      fun i => NSAddCardAdd.NSEqGtInl.inclOf_finBool_fin_eq2 den num e u a E mon m k' h11 i
  have h38 : ∀ i, x15 i - ub i ^ a * x12 i ^ E ∈ x10 :=
    fun i => NSAddCardAdd.NSEqGtInl.inclOf_finBool_fin_eq_gt_add_one den num e u a E mon m k' h11 i
  have hPdeg : ∀ i (ω : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d → ℝ) (c : ℝ) A,
      A ∈ wtLE p (fun _ : α ⊕ β => m + 1) K (ω ∘ NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i) c →
        P i A ∈ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K ω c :=
    fun i => (x4 (NSAddCardAdd.NSEqGtInl.inlTheoremFin i)
        (NSAddCardAdd.NSEqGtInl.injective_inlTheorem_eq i)).1
  have h39 : ∀ i,
      (relSpan p K (m + 1) k (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K (m + 1) (den i) (num i))).map (P
          i).toLinearMap ≤ x10 :=
    fun i => (Submodule.map_mono (NSEq.relSpan_le_relSpan3 h14 _)).trans
      (NSAddCardAdd.NSEqGtInl.relSpan_eval₂HomMapAlgebraMapEqGtGenPtInl_den den num e u a E mon (m + 1) k' x4 i)
  have h40 : ∀ i (M : Submodule K (Alg K fun _ : α ⊕ β => m + 1)) (c : ℝ) A,
      A ∈ M * wtLE p (fun _ : α ⊕ β => m + 1) K 1 c →
        P i A ∈
          M.map (P i).toLinearMap * wtLE p
              (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 c := by
    intro i M c A hA
    have h1 := Submodule.mem_map_of_mem (f := (P i).toLinearMap) hA
    rw [Submodule.map_mul] at h1
    exact mul_le_mul' le_rfl
        (Submodule.map_le_iff_le_comap.2 fun B hB => Submodule.mem_comap.2 (hPdeg i 1 c B hB)) h1
  have h41 : ∀ i, P i (NSEq.eval₂HomMapAlgebraMapEqGt p K (m + 1) (β := β) (den i)) = x17 i :=
      fun i => by
    rw [NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGt_add_one_eq]
    exact NSAddCardAdd.NSEqGtInl.eqGt_inlTheorem_eq_inclOf (m + 1) x4 i Sum.inl _
  have h42 : ∀ i, P i (NSEq.genPtEqGt p K (m + 1) (β := β) u) = ub i := fun i => by
    rw [NSDominates.FieldCharImpAlgOfSize.genPt_eq_inclOf_inl, ← rename_X (R := K) (Sum.inl : α → α ⊕ β) u]
    exact (NSAddCardAdd.NSEqGtInl.eqGt_inlTheorem_eq_inclOf (m + 1) x4 i Sum.inl (X u)).trans
        (by rw [rename_X]; try rfl)
  have h43 : ∀ i, P i (inclOf p _ K (rename (fun s => Sum.inl (e s)) (form i))) = x18 i :=
    fun i => NSAddCardAdd.NSEqGtInl.eqGt_inlTheorem_eq_inclOf (m + 1) x4 i _ _
  have h44 : ∀ i, V i ≤ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i 1 k Q (x5 i hQ))
  have h45 : ∀ i, V i ≤ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ' γ' :=
    fun i => Submodule.map_le_iff_le_comap.2 fun Q hQ => Submodule.mem_comap.2
        (hPdeg i τ' γ' Q (x6 i hQ))
  have h46 : ∀ q : Fin d → Alg K
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1), (∀ i, q i ∈ V i) →
      ∏ i, x12 i ^ E * q i ∈ Z 1 := by
    intro q hq
    have h47 : ∀ i, q i ∈ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k :=
      fun i => h44 i (hq i)
    have hrep : ∀ i, ∃ B, B ∈ wtLE p
        (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k ∧
        x12 i ^ E * q i - x15 i * B ∈ x10 * wtLE p
            (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
          (2 * E * (N + 1) + a + k + E) := by
      intro i
      obtain ⟨Q, hQ, hQq⟩ := Submodule.mem_map.1 (hq i)
      have h48 : P i Q = q i := hQq
      obtain ⟨B, hB, x20⟩ := hloc i Q hQ
      have h49 : P i B ∈ wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k := hPdeg i 1 k B hB
      refine ⟨P i B, h49, ?_⟩
      have hrel : x17 i ^ E * (q i - ub i ^ a * P i B) ∈ x10 * wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k := by
        have h1 := h40 i _ k _ x20
        simp only [map_mul, map_pow, map_sub] at h1
        rw [h41, h42, h48] at h1
        exact mul_le_mul' (h39 i) le_rfl h1
      have hx1 : x12 i ∈ wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 (N + 1) :=
        NSEq.wtLE_dep_le_wtLE (by linarith) (hX1 _ i)
      have hy1 : x13 i * x17 i ∈ wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 (N + 1) :=
        NSEq.wtLE_dep_le_wtLE (by linarith) (mul_mem_wtLE_dep_add (hX1 _ i) (h34 i))
      have x21 := NSDominates.FieldCharImpAlgOfSize.pow_sub_pow_mem_mul_wtLE_dep (M := x10) (by positivity) hx1 hy1 (hR1 i) E
      have hdiff : q i - ub i ^ a * P i B ∈ wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
          (a + k) := by
        refine sub_mem (NSEq.wtLE_dep_le_wtLE (by linarith) (h47 i)) ?_
        exact NSEq.wtLE_dep_le_wtLE (le_of_eq (by ring)) (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hX1 _ i) a) h49)
      have e1 : x12 i ^ E * q i - x15 i * P i B =
          (x12 i ^ E - (x13 i * x17 i) ^ E) * (q i - ub i ^ a * P i B) +
            (x17 i ^ E * (q i - ub i ^ a * P i B)) * x13 i ^ E -
              (x15 i - ub i ^ a * x12 i ^ E) * P i B := by ring
      have h50 : (0 : ℝ) ≤ 2 * E * (N + 1) := by positivity
      rw [e1]
      refine sub_mem (add_mem ?_ ?_) ?_
      · exact NSEq.mem_mul_wtLE_dep3 le_rfl
          (by linarith) (NSEq.mul_mem_mul_wtLE x21 hdiff)
      · exact NSEq.mem_mul_wtLE_dep3 le_rfl
          (by linarith) (NSEq.mul_mem_mul_wtLE hrel (pow_mem_wtLE_dep (hX1 _ i) E))
      · exact NSEq.mem_mul_wtLE_dep3 le_rfl
          (by linarith) (NSEq.mul_mem_mul_wtLE
              (NSEq.mem_mul_wtLE_dep le_rfl (h38 i)) h49)
    choose B hB x22 using hrep
    have hc0 : (0 : ℝ) ≤ E + k + 1 := by positivity
    have hdiff := NSDominates.FieldCharImpAlgOfSize.prod_mem_sub_prod_mem_mul_wtLE (M := x10) Finset.univ (fun i => x12 i ^ E * q i)
        (fun i => x15 i * B i) hc0
      (fun i _ => NSEq.wtLE_dep_le_wtLE (by linarith)
          (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hX1 _ i) E) (h47 i)))
      (fun i _ => NSEq.wtLE_dep_le_wtLE (by linarith) (mul_mem_wtLE_dep_add (hX1 _ i) (hB i)))
          (fun i _ => x22 i)
    rw [Finset.card_univ, Fintype.card_fin] at hdiff
    have x23 : ∏ i, x15 i * B i ∈
        Submodule.span K {∏ i, x15 i} * wtLE p
            (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
            (d * k) := by
      rw [Finset.prod_mul_distrib]
      refine Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) ?_
      have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem Finset.univ B (fun _ => (k : ℝ)) fun i _ => hB i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    refine NSEq.mem_null_add_one2 (j := 0) ?_ ?_ ?_
    · have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem Finset.univ (fun i => x12 i ^ E * q i)
          (fun _ => (E + k : ℝ))
        fun i _ =>
        NSEq.wtLE_dep_le_wtLE (le_of_eq (by ring)) (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hX1 _ i) E) (h47 i))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact NSEq.wtLE_dep_le_wtLE hA1 h1
    · have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem Finset.univ (fun i => x12 i ^ E * q i)
        (fun _ => (γ' + E * τ (.inr (.inl 1)) : ℝ)) fun i _ =>
          NSEq.wtLE_dep_le_wtLE (le_of_eq
              (by ring)) (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (h33 _ i) E) (h45 i (hq i)))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact NSEq.wtLE_dep_le_wtLE h10 h1
    · intro f
      cases f
      rw [h30]
      have e2 : ∏ i, x12 i ^ E * q i =
          ∏ i, x15 i * B i + (∏ i, x12 i ^ E * q i - ∏ i, x15 i * B i) := by ring
      rw [e2]
      refine add_mem (NSEq.mem_mul_wtLE_dep3 (le_sup_left.trans le_sup_left) ?_ x23)
        (NSEq.mem_mul_wtLE_dep3 (le_sup_right.trans le_sup_left) ?_ hdiff)
      · have : (d : ℝ) * k ≤ d * (E + k) := mul_le_mul_of_nonneg_left (by linarith) h19
        linarith
      · linarith
  have h51 : ∀ i, x17 i ^ E * x18 i ^ a' ∈
      (V i ⊔ x10) * wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k := fun i => by
    have h1 := h40 i _ k _ (x9 i)
    simp only [map_mul, map_pow] at h1
    rw [h41, h43, Submodule.map_sup] at h1
    exact mul_le_mul' (sup_le_sup le_rfl (h39 i)) le_rfl h1
  have x24 : ∏ i, x12 i ^ E * (x17 i ^ E * x18 i ^ a') ∈
      (Z 1 ⊔ x10) * wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
          (d * (k + (E * N + κ * a' + k) + E)) := by
    have hc₁ : (0 : ℝ) ≤ E * N + κ * a' + k := by positivity
    have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mul_mem_mul V x10 (Z 1) (fun i => x12 i ^ E)
        (fun i => x17 i ^ E * x18 i ^ a')
      (c := (k : ℝ)) (c₁ := (E * N + κ * a' + k : ℝ)) (c₂ := (E : ℝ)) h18 hc₁ h16
      (fun i => (h44 i).trans (NSEq.wtLE_dep_le_wtLE (by
        have := mul_nonneg h16 h17
        have := mul_nonneg h20 h22
        linarith)))
      (fun i => NSEq.wtLE_dep_le_wtLE (le_of_eq (by ring)) (pow_mem_wtLE_dep (hX1 _ i) E))
      h46 h51
      (fun i => NSEq.wtLE_dep_le_wtLE (by linarith)
          (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (h34 i) E) (pow_mem_wtLE_dep (h36 i) a')))
    rw [Fintype.card_fin] at h1
    exact h1
  set g := ∏ i, x12 i ^ E * x17 i ^ E with hg
  set α' := fun (i : Fin d) (j : μ) => (form i).coeff (mon j) with hα'
  set ℓ := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, true))), i))
            with hℓ
  set tt := fun (b : Fin d → μ) (i : Fin d) =>
    inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inl (b i))), i)) with x25
  set add2 := fun (b : Fin d → μ) (i : Fin d) => ∑ j, α' i j •
    inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
            (X (.inr (.inr (.inr (b i, j, false))), i))
            with h52
  set F' := fun (b : Fin d → μ) (j : ℕ) => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, field54 i' ^ Γ i else x18 i ^ a'
        with hF'
  have h53 : ∀ i, x18 i = ∑ j, α' i j • inclOf p
      (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (rename (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl (e s)))
          (monomial (mon j) (1 : K))) :=
      fun i => by
    have h1 := congrArg
        (fun F => inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
      (rename (fun s => NSAddCardAdd.NSEqGtInl.inlTheoremFin (μ := μ) i (Sum.inl (e s))) F))
          (NSAddCardAdd.NSEqGtInl.eq_sum_coeff_smul mon x2 hsurj (x8 i))
    simp only [map_sum, map_smul] at h1
    exact h1
  have h54 : ∀ b i, ℓ b i - (tt b i * x18 i + field54 i * add2 b i) ∈ x10 := fun b i => by
    rw [h53 i]
    simp only [hℓ, h52]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, ← smul_sub]
    exact Submodule.smul_mem _ _ (NSAddCardAdd.NSEqGtInl.inclOf_finBool_fin_eq3 den num e u a E mon m
        k' h11 i (b i) j)
  have h55 : ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) = d * (E + E * N) + κ + 1 := by push_cast; ring
  have h56 : (0 : ℝ) ≤ d * (E + E * N) := by positivity
  have h57 : (1 : ℝ) ≤ ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by rw [h55]; linarith
  have h58 : g ∈ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
      ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) := by
    have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem Finset.univ (fun i => x12 i ^ E * x17 i ^ E)
        (fun _ => (E + E * N : ℝ))
        fun i _ =>
      NSEq.wtLE_dep_le_wtLE (le_of_eq
          (by ring)) (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep (hX1 _ i) E) (pow_mem_wtLE_dep (h34 i) E))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact NSEq.wtLE_dep_le_wtLE (by rw [h55]; linarith) h1
  have h59 : ∀ (b : Fin d → μ) (i : Fin d) (flag : Bool), ∑ j, α' i j •
      inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K
              (X (.inr (.inr (.inr (b i, j, flag))), i)) ∈
        wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
                ((d * (E + E * N) + κ + 1 : ℕ) : ℝ) :=
    fun b i flag => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (NSEq.wtLE_dep_le_wtLE h57 (hX1 _ i))
  have h60 : ∀ (b : Fin d → μ) (j : Fin d), F' b (j + 1) ∈ wtLE p _ K 1 addMulAddAddMulAddAdd ∧
      F' b (j + 1) ∈ (Submodule.span K {(∏ i, field54 i) ^ Γ j} ⊔ x10 ⊔ Submodule.span K {F' b j}) *
        wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 addMulAddAddMulAddAdd :=
    fun b => hD p K (NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d) (m + 1) x10 g x18 (ℓ b) (tt b) field54
        (add2 b) h58 fun i =>
      ⟨NSEq.wtLE_dep_le_wtLE (by rw [h55]; linarith) (h36 i), h59 b i true,
        NSEq.wtLE_dep_le_wtLE h57 (hX1 _ i), NSEq.wtLE_dep_le_wtLE h57 (hX1 _ i),
            h59 b i false, h54 b i⟩
  have h61 : g ∈ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ'
      (d * (E * t + E * (t * N))) := by
    have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem Finset.univ (fun i => x12 i ^ E * x17 i ^ E)
      (fun _ => (E * t + E * (t * N) : ℝ)) fun i _ =>
        mul_mem_wtLE_dep_add (NSEq.wtLE_dep_le_wtLE (mul_le_mul_of_nonneg_left (hτ _).2 h16) (pow_mem_wtLE_dep
            (h33 _ i) E))
          (pow_mem_wtLE_dep (h35 i) E)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    exact h1
  have h62 : ∀ (b : Fin d → μ) (j : ℕ), j < d →
      F' b (j + 1) ∈ wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ' (γ (j + 1)) := by
    intro b j h63
    have h64 : 1 ≤ d := by omega
    set Af : ℕ → ℝ := fun i => ((a' + Γ i : ℕ) : ℝ) * s + ((d - 1 : ℕ) : ℝ) *
        ((Γ i : ℝ) * τ (.inr (.inl 3)))
      with h65
    set boolFinAbbrevAbbrev : ℝ := (a' : ℝ) * (t * κ) with h66
    have h67 : 0 ≤ boolFinAbbrevAbbrev := by positivity
    have hfac : ∀ i : Fin d,
        (if (i : ℕ) < j + 1 then ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, field54 i' ^ Γ i
        else x18 i ^ a') ∈ wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ'
          (if (i : ℕ) < j + 1 then Af i else boolFinAbbrevAbbrev) := by
      intro i
      by_cases hi : (i : ℕ) < j + 1
      · rw [ite_eq_left hi, ite_eq_left hi]
        have h68 : ℓ b i ∈ wtLE p
            (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K τ' s :=
          Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
              (NSEq.wtLE_dep_le_wtLE (x3 (b i) j) (h33 _ i))
        have h1 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem (Finset.univ.erase i) (fun i' => field54 i' ^ Γ i)
          (fun _ => (Γ i : ℝ) * τ (.inr (.inl 3))) fun i' _ => pow_mem_wtLE_dep (h33 _ i') (Γ i)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin,
          nsmul_eq_mul] at h1
        exact mul_mem_wtLE_dep_add (pow_mem_wtLE_dep h68 (a' + Γ i)) h1
      · rw [ite_eq_right hi, ite_eq_right hi]
        exact pow_mem_wtLE_dep (h37 i) a'
    have x26 := NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_dep_sum_mem Finset.univ _
        (fun i : Fin d => if (i : ℕ) < j + 1 then Af i else boolFinAbbrevAbbrev)
      fun i _ => hfac i
    have hsum : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else boolFinAbbrevAbbrev) ≤
        ∑ i ∈ Finset.range (j + 1), Af i + d * boolFinAbbrevAbbrev := by
      have h1 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else boolFinAbbrevAbbrev) ≤
          ∑ i : Fin d, ((if (i : ℕ) < j + 1 then Af i else 0) + boolFinAbbrevAbbrev) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> linarith
      have h2 : ∑ i : Fin d, (if (i : ℕ) < j + 1 then Af i else 0) =
          ∑ i ∈ Finset.range (j + 1), Af i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => if i < j + 1 then Af i else 0) d,
          ← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
      rw [Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h1
      exact h1
    have h69 : ∑ i ∈ Finset.range (j + 1), Af i = ∑ i ∈ Finset.range (j + 1),
        (((a' : ℝ) + (Γ i : ℝ)) * s + (Γ i : ℝ) * ((d : ℝ) - 1) * τ (.inr (.inl 3))) :=
      Finset.sum_congr rfl fun i _ => by
        simp only [h65]
        push_cast [Nat.cast_sub h64]
        ring
    have h70 := hγ j h63
    push_cast at h70
    have h71 : (d : ℝ) * boolFinAbbrevAbbrev = d * a' * t * κ := by rw [h66]; ring
    refine NSEq.wtLE_dep_le_wtLE ?_ (mul_mem_wtLE_dep_add h61 x26)
    linarith [hsum, h69, h70, h71]
  have eq_zero_and_pderivEq : ∀ (b : Fin d → μ) (j : ℕ), j ≤ d →
      F' b j ∈ (Z (j + 1) ⊔ x10) * wtLE p
          (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1
        (d * (k + (E * N + κ * a' + k) + E)) ∧ (1 ≤ j → F' b j ∈ Z (j + 1)) := by
    intro b j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, fun h => absurd h (by norm_num)⟩
      have e0 : F' b 0 = ∏ i, x12 i ^ E * (x17 i ^ E * x18 i ^ a') := by
        simp only [hF', hg, Nat.not_lt_zero, ↓reduceIte]
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by ring
      rw [e0]
      exact x24
    | succ j ih =>
      intro hj
      have h63 : j < d := hj
      have ih1 := (ih h63.le).1
      obtain ⟨h6, h72⟩ := h60 b ⟨j, h63⟩
      have hle : (Submodule.span K {(∏ i, field54 i) ^ Γ j} ⊔ x10 ⊔ Submodule.span K {F' b j}) *
            wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 addMulAddAddMulAddAdd ≤
          (Submodule.span K {(∏ i, field54 i) ^ Γ j} ⊔ x10 ⊔ Z (j + 1)) *
            wtLE p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K 1 k' := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        refine sup_le (sup_le ?_ ?_) ?_
        · exact mul_le_mul' (le_sup_left.trans le_sup_left) (NSEq.wtLE_dep_le_wtLE h8)
        · exact mul_le_mul' (le_sup_right.trans le_sup_left) (NSEq.wtLE_dep_le_wtLE h8)
        · exact (NSDominates.FieldCharImpAlgOfSize.span_mul_wtLE_dep ih1).trans
            (mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                (NSEq.wtLE_dep_le_wtLE h15))
      have hmem : F' b (j + 1) ∈ Z (j + 1 + 1) := by
        refine NSEq.mem_null_add_one2 (j := j + 1) (NSEq.wtLE_dep_le_wtLE h8 h6)
            (h62 b j h63) ?_
        intro f
        cases f
        rw [hUs j]
        exact hle h72
      exact ⟨NSEq.mem_mul_wtLE_dep hs₀ (Submodule.mem_sup_left hmem), fun _ => hmem⟩
  have h73 : ∀ l, ev K (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) x
      (inclOf p (fun _ : NSDominates.FieldCharImpAlgOfSize.FinBoolDef α β μ × Fin d => m + 1) K (X l)) =
          (x l).coeff 0 ^ p ^ m :=
      fun l => by
    rw [NSAddCardAdd.NSEqGtInl.eq_gt_inclOf_eq_gt, eval_X]
  have hp0 : p ^ m ≠ 0 := pow_ne_zero m (Fact.out : p.Prime).ne_zero
  rcases Nat.eq_zero_or_pos d with h19 | h64
  · subst h19
    exfalso
    have h1 := hx' 1 (NSEq.mem_null_add_one2 (j := 0) (NSEq.one_alg_dep_mem_wtLE_dep
        (Nat.cast_nonneg _))
      (NSEq.one_alg_dep_mem_wtLE_dep (by simpa using h10)) fun f => by
        cases f
        rw [h30, Finset.univ_eq_empty, Finset.prod_empty]
        have h2 : (1 : Alg K _) ∈ (Submodule.span K {1} ⊔ ⊥ ⊔ x10) * wtLE p _ K 1 (k' : ℝ) :=
          NSEq.mem_span_one_alg ⊥ x10 (NSEq.one_alg_dep_mem_wtLE_dep (Nat.cast_nonneg _))
        rw [sup_bot_eq] at h2
        exact NSEq.mem_mul_wtLE_dep3 le_sup_left le_rfl h2)
    rw [map_one] at h1
    exact one_ne_zero h1
  by_contra hcon
  push Not at hcon
  have hnz : ∀ i, (x (.inr (.inl 1), i)).coeff 0 ≠ 0 ∧
      (eval (fun l => x (.inl (.inl l), i)) (den i)).coeff 0 ≠ 0 ∧
      (x (.inr (.inl 3), i)).coeff 0 ≠ 0 ∧
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ≠ 0 := by
    intro i
    have h := hcon i
    have h74 : (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det =
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det.coeff 0 :=
      (RingHom.map_det (WittVector.constantCoeff (p := p) (R := K))
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i))).symm
    rw [WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ← h74]
      at h
    simp only [ne_eq, mul_eq_zero, not_or] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hα0 : ∀ i, (fun j => α' i j) ≠ 0 := by
    intro i h0
    apply x7 i
    rw [NSAddCardAdd.NSEqGtInl.eq_sum_coeff_smul mon x2 hsurj (x8 i)]
    exact Finset.sum_eq_zero fun j _ => by
      rw [show (form i).coeff (mon j) = 0 from congrFun h0 j, zero_smul]
  have h75 : ∀ i, ∃ b,
      ∑ j, α' i j * (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m ≠ 0 := by
    intro i
    by_contra h76
    push Not at h76
    have h77 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0 ^ p ^ m).det = 0 := by
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun j => α' i j, hα0 i, funext fun b => ?_⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← h76 b]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h78 := RingHom.map_det (iterateFrobenius K p m)
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0)
    have h1 :
      (Matrix.of fun b j => (x (.inr (.inr (.inr (b, j, true))), i)).coeff 0).det ^ p ^ m = 0 := by
      rw [← iterateFrobenius_def, h78]
      exact h77
    exact (hnz i).2.2.2 ((pow_eq_zero_iff hp0).1 h1)
  choose b hb using h75
  have h79 := hx' _ ((eq_zero_and_pderivEq b d le_rfl).2 h64)
  have h81 : F' b d = g * ∏ i : Fin d,
      (ℓ b i ^ (a' + Γ i) * ∏ i' ∈ Finset.univ.erase i, field54 i' ^ Γ i) := by
    simp only [hF']
    exact congrArg (g * ·) (Finset.prod_congr rfl fun i _ => ite_eq_left i.isLt)
  rw [h81, hg, map_mul, map_prod, map_prod] at h79
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_)
      (Finset.prod_ne_zero_iff.2 fun i _ => ?_) h79
  · rw [map_mul, map_pow, map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
    · simp only [h26]
      rw [h73]
      exact pow_ne_zero _ (hnz i).1
    · simp only [h29]
      rw [NSAddCardAdd.NSEqGtInl.eq_gt_inclOf_eq_gt, eval_rename]
      have h2 := pow_ne_zero (p ^ m) (hnz i).2.1
      rw [NSAddCardAdd.NSEqGtInl.eval_coeff_zero_pow] at h2
      exact h2
  · rw [map_mul, map_pow, map_prod]
    refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun i' _ => ?_)
    · simp only [hℓ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, h73]
      exact hb i
    · rw [map_pow]
      refine pow_ne_zero _ ?_
      simp only [h28]
      rw [h73]
      exact pow_ne_zero _ (hnz i').2.2.1

end ExplicitBounds2.NS393.NSZeroLt
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 NS393.NSZeroLt

theorem HeightResidueShort.predImp_zeroLt2 : PredImpStructure NSAddCardAdd.ZeroLtImp2 := fun _ _ _ h =>
  zeroLt23 (mul_add_mul_add_mul_le_add h) (one_add_mul_add h)

end ExplicitBounds2.NS393.Zero4
