import Arithmetic.ExplicitBounds.Zero.HeightResidueShort
import Arithmetic.ExplicitBounds.NSDominates.ProdMemWtLEMul
import Arithmetic.ExplicitBounds.NSDominates.AbsNoneEq
import Arithmetic.ExplicitBounds.NSEqGtTeichmuller.FactPrime

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 CoreLib CoreLib.JetTheory.Jet MvPolynomial

private theorem factPrime118 : NSEq.FactPrimeField := NSEqGtTeichmuller.factPrime120

private theorem existsSubmodule_mul_add_mul (factPrime120 : NSEq.FactPrimeField) {n : ℕ} (N : ℕ) (hn : 0 < n) (k κ a b
    : ℕ)
    (hb : b = a * (N + κ + 2 * k + 1) + 1) (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K]
    [CharP K p] [Finite α] [Finite β] (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ) (hden : den.totalDegree ≤ N)
    (hnum : ∀ l, (num l).totalDegree ≤ N) (h6 : NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) (i1 : NSDominates.FieldCharImpAlgOfSize.Imp6 p K n den num e u τ γ κ k) :
    NSDominates.FieldCharImpAlgOfSize.ExistsSubmoduleLe p K n den num e u τ (a * γ + t₀ * (((n * N + N + 1) * 1 : ℕ) : ℝ)) a a κ
      (n * (b - 1) + n + a) (b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  classical
  obtain ⟨m, P, R, A, h, hPR, oneAddListHeight2_2, hhom, hY⟩ := i1
  obtain ⟨x2, -, -, h9, -⟩ := factPrime120 p K n
  obtain ⟨T, x3, x4, h10, x5⟩ := x2 α β den num N 1 hn one_pos hden hnum h6
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := NSEq.eval₂HomMapAlgebraMapEqGt p K n (β := β) den with x6
  set H : NSEq.AlgEqGt K n (α ⊕ β) := inclOf p _ K (rename
      (fun s => Sum.inl (e s)) h) with a4
  set mul8 : NSEq.AlgEqGt K n (α ⊕ β) := NSEq.genPtEqGt p K n (β := β) u with
      hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have h11 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
      fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ wtLE p (fun _ : α ⊕ β => n) K 1 N := NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGt_eq_mem_wtLE hn hden
  have hH : H ∈ wtLE p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := inclOf_dep_mem_wtEq (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_wtLE_dep_iff.2 fun c hc => le_of_eq (mem_wtEq_dep_iff.1 h1 c hc)
  have h14 : mul8 ∈ wtLE p
      (fun _ : α ⊕ β => n) K 1 1 := NSDominates.FieldCharImpAlgOfSize.genPt_mem_wtLE_one hn (Sum.inl u : α ⊕ β)
  have h15 : ∀ x : NSEq.AlgEqGt K n α, x ∈ wtLE p _ K 1 (a * k) →
      NSEq.eqGt10 p K n Sum.inl x ∈ wtLE p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (h9 Sum.inl Sum.inl_injective).1 1 _ x hx
  have h16 : ∀ x : NSEq.AlgEqGt K n (α ⊕ β), x ∈ wtLE p _ K 1 (a * k) → T x ∈ wtLE p _ K 1
      k' := fun x hx =>
    NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (h10 1 1 _ x zero_le_one h11 hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (NSEq.AlgEqGt K n (α ⊕ β)) :=
      Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have h17 : ∀ c : ℕ, NSEq.wtGEEqGt p K n ((1 : ℕ) : ℝ) c (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n
      den num) =
      relSpan p K n c (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) :=
    fun c => by simp only [NSEq.wtGEEqGt, relSpan, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, oneAddListHeight2_2, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h16 _ (NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h10 τ t₀ _ _ ht₀ hτ (NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_mul _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ wtLE p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - mul8 ^ a * B) ∈
          relSpan p K n k' (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h16 _ (NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_mul _
          fun j => (hPR (f j)).2.2.1), ?_⟩
      have x7 := NSDominates.FieldCharImpAlgOfSize.field_prod_sub_pow (den := den) (num := num) (fun j => P (f j))
          (fun j => R (f j)) mul8
        fun j => (hPR (f j)).2.2.2.2
      have x8 : ∏ j, P (f j) - mul8 ^ a * ∏ j, R (f j) ∈ wtLE p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_mul _
            fun j => (hPR (f j)).2.1) ?_)
          (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep h14 a)
              (NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := x5 b _ hb1 x8 x7
      rw [h17] at hT
      have h18 : T (∏ j, P (f j) - mul8 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - mul8 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, NSDominates.FieldCharImpAlgOfSize.genPt_eq_eqGt_inl, ← map_pow, x3]
      rw [h18] at hT
      have hmul := NSDominates.FieldCharImpAlgOfSize.mul_mem_mul_wtLE_one hT (pow_mem_wtLE_dep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - mul8 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - mul8 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine NSDominates.FieldCharImpAlgOfSize.relSpan_mul_wtLE_one _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - mul8 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - mul8 ^ a * B₁) + D ^ (n * (b - 1) + n + a) *
              (y - mul8 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - mul8 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - mul8 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : NSEq.AlgEqGt K n (α ⊕ β) := ∑ i, NSEq.eqGt10 p K n Sum.inl (A i) * P i
      with h19
    have h20 : Y ^ a = ∑ f : Fin a → Fin m, NSEq.eqGt10 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P
        (f j) := by
      rw [h19, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => NSEq.eqGt10 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have x7 : NSEq.field11 p K n den num ((D * H) ^ a - Y ^ a) :=
        NSDominates.FieldCharImpAlgOfSize.field_pow_sub_pow a hY
    have h22 : Y ∈ wtLE p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_wtLE_dep_add
          ((h9 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have x8 : (D * H) ^ a - Y ^ a ∈ wtLE p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (pow_mem_wtLE_dep (mul_mem_wtLE_dep_add hD hH) a) ?_)
          (NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (pow_mem_wtLE_dep h22 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := x5 b _ hb1 x8 x7
    rw [h17] at hT
    have h24 : (D * H) ^ a = NSEq.eqGt10 p K n Sum.inl
        (((NSEq.eval₂HomMapAlgebraMap p K (genPt p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * inclOf p _ K
            (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h9 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
          ← NSDominates.FieldCharImpAlgOfSize.eval₂HomMapAlgebraMapEqGt_eq_eqGt_inl]
      rfl
    have h25 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h24, x3, x4, ← h24]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m,
        NSEq.eqGt10 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h20, map_sum]
      exact Finset.sum_congr rfl fun f _ => x3 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) *
              (D ^ (n * (b - 1)) * NSEq.eqGt10 p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, h25, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) *
          (NSEq.eqGt10 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) = ∑ f : Fin a → Fin
              m,
              T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * NSEq.eqGt10 p K n Sum.inl (∏ j, A (f
                  j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        relSpan p K n k' (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 k' ≤
        (𝒳 ⊔ relSpan p K n k' (NSEq.eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num)) * _) ?_
      refine NSDominates.FieldCharImpAlgOfSize.relSpan_mul_wtLE_one _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine NSDominates.FieldCharImpAlgOfSize.mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hD _)
          (h15 _ (NSDominates.FieldCharImpAlgOfSize.prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

private theorem add_pow_le8 {A : ℕ} {G G' : ℕ → ℕ} (hG : Pred28 A G G') (x : ℕ) :
    (A + x + 2) ^ 9 ≤ G' x := by
  have h9 : ∀ y, (A + y + 2) ^ (A + 10) ^ 2 ≤ G y := hG.1.2
  have hpos : (A + 10) ^ 2 ≠ 0 := by positivity
  have fn99 : id ≤ G := fun y =>
    (Nat.le_add_left y A).trans ((Nat.le_succ _).trans ((Nat.le_succ _).trans
      ((Nat.le_self_pow hpos _).trans (h9 y))))
  have h10 : x ≤ G^[8] x := Function.id_le_iterate_of_id_le fn99 8 x
  have h8 : G x ≤ G^[9] x := by
    rw [Function.iterate_succ_apply']
    exact hG.1.1 h10
  have h11 : 9 ≤ (A + 10) ^ 2 :=
    (by norm_num : 9 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (Nat.le_add_left 10 A) 2)
  calc (A + x + 2) ^ 9 ≤ (A + x + 2) ^ (A + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h11
    _ ≤ G x := h9 x
    _ ≤ G^[9] x := h8
    _ ≤ G' x := hG.2 x

private theorem mul_pow_add_mul_pow_add_mul {S : ℕ} (hS : 2 ≤ S) :
    4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 ≤ S ^ 9 := by
  have h1 : 1 ≤ S := by omega
  have h2 : S ≤ S ^ 2 := by nlinarith
  have h3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have h4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have h5 : 32 ≤ S ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ S ^ 5 := Nat.pow_le_pow_left hS 5
  have h8 : S ^ 9 = S ^ 4 * S ^ 5 := by ring
  have h9 : 1 ≤ S ^ 4 := by nlinarith
  rw [h8]
  nlinarith

theorem HeightResidueShort.predImp_zeroLt : PredImpStructure NSAddCardAdd.ZeroLtImpExistsLe := by
  intro A G G' hG n N hn
  refine ⟨(n * N + N + 1) * 1, ?_, fun k κ a => ?_⟩
  · refine le_trans ?_ (add_pow_le8 hG (n + N))
    have hS : 2 ≤ A + (n + N) + 2 := by omega
    have hq := mul_pow_add_mul_pow_add_mul hS
    have hn' : n ≤ A + (n + N) + 2 := by omega
    have hN' : N ≤ A + (n + N) + 2 := by omega
    have hm : n * N ≤ (A + (n + N) + 2) ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul hn' hN'
    nlinarith
  refine ⟨n * (a * (N + κ + 2 * k + 1) + 1 - 1) + n + a,
    (a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N + a * k +
      (n * N + N + 1) * 1, ?_, fun p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum h6 hτ i1 =>
      existsSubmodule_mul_add_mul factPrime118 N hn k κ a _ rfl p K α β σ den num e u τ γ t₀ hden hnum
        h6 hτ i1⟩
  refine le_trans ?_ (add_pow_le8 hG (n + N + k + κ + a))
  set S := A + (n + N + k + κ + a) + 2 with x2
  have hS : 2 ≤ S := by omega
  have hnS : n ≤ S := by omega
  have h9 : N ≤ S := by omega
  have h10 : k ≤ S := by omega
  have h11 : κ ≤ S := by omega
  have haS : a ≤ S := by omega
  rw [Nat.add_sub_cancel]
  calc n * (a * (N + κ + 2 * k + 1)) + n + a +
        ((a * (N + κ + 2 * k + 1) + 1) + n * N * (a * (N + κ + 2 * k + 1) + 1) + (a + n) * N +
          a * k + (n * N + N + 1) * 1)
      ≤ S * (S * (S + S + 2 * S + 1)) + S + S +
        ((S * (S + S + 2 * S + 1) + 1) + S * S * (S * (S + S + 2 * S + 1) + 1) + (S + S) * S +
          S * S + (S * S + S + 1) * 1) := by gcongr
    _ = 4 * S ^ 4 + 5 * S ^ 3 + 10 * S ^ 2 + 4 * S + 2 := by ring
    _ ≤ S ^ 9 := mul_pow_add_mul_pow_add_mul hS

end ExplicitBounds2.NS393.Zero4
