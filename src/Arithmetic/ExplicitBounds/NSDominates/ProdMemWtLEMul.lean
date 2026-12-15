import Arithmetic.ExplicitBounds.NSDominates.IterateFrobeniusSubOne
import Arithmetic.ExplicitBounds.FintypeDecidable3
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE

noncomputable section

namespace ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize

open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open ExplicitBounds2.NSEq (AlgEqGt field11 eqGt10 eval₂HomMapAlgebraMapEqGt genPtEqGt eval₂HomMapAlgebraMap
    eval₂HomMapAlgebraMapEqGtGenPtInl wtGEEqGt)

section Helpers

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_wtLE_dep3 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : AlgEqGt K n ι}
    (h : A ∈ wtLE p _ K ω x) (hxy : x ≤ y) : A ∈ wtLE p _ K ω y :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 h a ha).trans hxy

theorem prod_mem_wtLE_mul {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → AlgEqGt K n ι)
    (h : ∀ j, A j ∈ wtLE p _ K ω γ) : ∏ j, A j ∈ wtLE p _ K ω (a * γ) := by
  simpa using ExplicitBounds2.Jet.prod_mem_wtLE_dep_sum_mem Finset.univ A (fun _ => γ) fun j _ => h j

theorem mul_mem_mul_wtLE_one {ι : Type} {M : Submodule K (AlgEqGt K n ι)} {c c' : ℝ}
    {x y : AlgEqGt K n ι} (hx : x ∈ M * wtLE p _ K 1 c) (hy : y ∈ wtLE p _ K 1 c') :
    x * y ∈ M * wtLE p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd => simpa only [mul_assoc] using Submodule.mul_mem_mul hm (mul_mem_wtLE_dep_add hd hy)
  | add x _ z _ hx hz => simpa only [add_mul] using add_mem hx hz

theorem relSpan_mul_wtLE_one {ι κ : Type} (r : WittPt p κ (AlgEqGt K n ι)) {b k : ℕ} {c c' : ℝ}
    (hb : b ≤ k) (hc : c ≤ c') :
    Arithmetic2.relSpan p K n b r * wtLE p _ K 1 c ≤ Arithmetic2.relSpan p K n k r * wtLE p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h =>
    mem_wtLE_dep3 h (by exact_mod_cast hb))) fun _ h => mem_wtLE_dep3 h hc

private def fn42 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : VarT fun _ : ι => n := ⟨(l, j), h⟩

theorem genPt_mem_wtLE_one {ι : Type} (hn : 0 < n) (l : ι) :
    genPtEqGtCoeffZero p K n l ∈ wtLE p _ K 1 1 := by
  have hu : (genPt p (fun _ : ι => n) K l).coeff 0 = (X (fn42 l 0 hn) : AlgEqGt K n ι) :=
    dite_eq_left hn
  rw [genPtEqGtCoeffZero, hu, X_pow_eq_monomial]
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), wdeg, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [varWt, fn42, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
private theorem eqGt_inl_imp_genPt {α β : Type} (a : α) (j : ℕ) :
    eqGt10 p K n (Sum.inl : α → α ⊕ β) ((genPt p (fun _ : α => n) K a).coeff j) =
      (genPt p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (genPt p (fun _ : α => n) K a).coeff j = X (fn42 a j h) := dite_eq_left h
    rw [e, eqGt10, ev, aeval_X]
    rfl
  · have e : (genPt p (fun _ : α => n) K a).coeff j = 0 := dite_eq_right h
    have e' : (genPt p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dite_eq_right h
    rw [e, e', map_zero]

theorem field_prod_sub_pow {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {a : ℕ} (P R : Fin a → AlgEqGt K n (α ⊕ β))
    (g : AlgEqGt K n (α ⊕ β)) (h : ∀ j, field11 p K n den num (P j - g * R j)) :
    field11 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    simpa [sub_eq_zero] using h j S x h0 hrel
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj,
    Finset.prod_mul_distrib, Fin.prod_const, sub_self]

theorem field_pow_sub_pow {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {Y Z : AlgEqGt K n (α ⊕ β)} (a : ℕ)
    (h : field11 p K n den num (Y - Z)) :
    field11 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem genPt_eq_eqGt_inl {α β : Type} (u : α) :
    genPtEqGt p K n (β := β) u = eqGt10 p K n Sum.inl (genPtEqGtCoeffZero p K n u) := by
  rw [genPtEqGtCoeffZero, map_pow, eqGt_inl_imp_genPt]
  rfl

theorem eval₂HomMapAlgebraMapEqGt_eq_eqGt_inl {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    eval₂HomMapAlgebraMapEqGt p K n (β := β) den =
      eqGt10 p K n Sum.inl ((eval₂HomMapAlgebraMap p K (genPt p (fun _ : α => n) K) den).coeff 0 ^
        p ^ (n - 1)) := by
  rw [map_pow, eval₂HomMapAlgebraMapEqGt]
  congr 1
  have x2 : (WittVector.map (eqGt10 p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (eval₂HomMapAlgebraMap p K (genPt p (fun _ : α => n) K)) =
        eval₂HomMapAlgebraMap p K fun a => genPt p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [eval₂HomMapAlgebraMap, comp_eval₂Hom, eval₂HomMapAlgebraMap]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      exact WittVector.ext fun j => (WittVector.map_coeff _ _ _).trans (eqGt_inl_imp_genPt a j)
  rw [← x2, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem eval₂HomMapAlgebraMapEqGt_eq_mem_wtLE {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)}
    {N : ℕ} (hden : den.totalDegree ≤ N) :
    eval₂HomMapAlgebraMapEqGt p K n (β := β) den ∈ wtLE p (fun _ : α ⊕ β => n) K 1 N := by
  have key : eval₂HomMapAlgebraMapEqGt p K n (β := β) den = ((iterateFrobeniusSubOne p n (AlgEqGt K n (α ⊕ β))).comp
      (eval₂HomMapAlgebraMap p K fun a => genPt p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, eval₂HomMapAlgebraMap, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((iterateFrobeniusSubOne p n (AlgEqGt K n (α ⊕ β))).comp
      (WittVector.map (algebraMap K (AlgEqGt K n (α ⊕ β))))) (den.coeff m) =
        algebraMap K (AlgEqGt K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, iterateFrobenius_eq_coeff_zero, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_wtLE_dep3
    (ExplicitBounds2.Jet.prod_mem_wtLE_dep_sum_mem _ _ (fun i => (m i : ℝ) * 1)
      fun i _ => pow_mem_wtLE_dep (genPt_mem_wtLE_one (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end Helpers

theorem existsSubmodule_den_num_mul (n N : ℕ) (hn : 0 < n) : ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ,
    ∀ (p : ℕ) [Fact p.Prime] (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
      (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
      (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
      (∀ l, (num l).totalDegree ≤ N) → eval₂HomMapAlgebraMapEqGt p K n (β := β) den ≠ 0 →
      (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → Imp6 p K n den num e u τ γ κ k →
      ExistsSubmoduleLe p K n den num e u τ (a * γ + t₀ * t) a a κ E k' := by
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + (n + a), b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum x2 hτ x3
  classical
  obtain ⟨m, P, R, A, h, hPR, oneAddListHeight2_2, hhom, hY⟩ := x3
  obtain ⟨x4, -, -, h6, -⟩ := factPrime118 p K n
  obtain ⟨T, x5, x6, h8, x7⟩ := x4 α β den num N 1 hn one_pos hden hnum x2
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := eval₂HomMapAlgebraMapEqGt p K n (β := β) den
  set H : AlgEqGt K n (α ⊕ β) := inclOf p _ K (rename (fun s => Sum.inl (e s)) h)
  set mul8 : AlgEqGt K n (α ⊕ β) := genPtEqGt p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have h9 : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 :=
    fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ wtLE p (fun _ : α ⊕ β => n) K 1 N := eval₂HomMapAlgebraMapEqGt_eq_mem_wtLE hn hden
  have hH : H ∈ wtLE p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := inclOf_dep_mem_wtEq (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn)
      (hhom.rename_isHomogeneous (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_wtLE_dep_iff.2 fun c hc => le_of_eq (mem_wtEq_dep_iff.1 h1 c hc)
  have h10 : mul8 ∈ wtLE p (fun _ : α ⊕ β => n) K 1 1 := genPt_mem_wtLE_one hn (Sum.inl u : α ⊕ β)
  have h11 : ∀ (c : ℝ) (x : AlgEqGt K n α), x ∈ wtLE p _ K 1 c →
      eqGt10 p K n Sum.inl x ∈ wtLE p (fun _ : α ⊕ β => n) K 1 c :=
    fun c x hx => (h6 Sum.inl Sum.inl_injective).1 1 c x hx
  have h14 : ∀ x : AlgEqGt K n (α ⊕ β), x ∈ wtLE p _ K 1 (a * k) → T x ∈ wtLE p _ K 1 k' := by
    refine fun x hx => mem_wtLE_dep3 (h8 1 1 _ x zero_le_one h9 hx) ?_
    have : ((a * k + (n * N + N + 1) * 1 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
    push_cast at this ⊢
    linarith
  have h15 : ∀ c : ℕ, wtGEEqGt p K n ((1 : ℕ) : ℝ) c (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) =
      Arithmetic2.relSpan p K n c (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) :=
    fun c => by simp only [wtGEEqGt, Arithmetic2.relSpan, Nat.cast_one]
  let 𝒳 : Submodule K (AlgEqGt K n (α ⊕ β)) :=
    Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  refine ⟨𝒳, ?_, ?_, ?_, h, oneAddListHeight2_2, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h14 _ (prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact h8 τ t₀ _ _ ht₀ hτ (prod_mem_wtLE_mul _ fun j => (hPR (f j)).1)
  ·
    have gen : ∀ f : Fin a → Fin m, ∃ B ∈ wtLE p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + (n + a)) * (T (∏ j, P (f j)) - mul8 ^ a * B) ∈
          Arithmetic2.relSpan p K n k' (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), h14 _ (prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have x8 := field_prod_sub_pow (den := den) (num := num) (fun j => P (f j))
        (fun j => R (f j)) mul8 fun j => (hPR (f j)).2.2.2.2
      have x9 : ∏ j, P (f j) - mul8 ^ a * ∏ j, R (f j) ∈ wtLE p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_wtLE_dep3 (prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.1) ?_)
          (mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep h10 a)
            (prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have : ((a * (1 + k) : ℕ) : ℝ) ≤ b := by exact_mod_cast hab (1 + k) (by omega)
          push_cast at this ⊢
          linarith
      have hT := x7 b _ hb1 x9 x8
      have h16 : T (∏ j, P (f j) - mul8 ^ a * ∏ j, R (f j)) =
          T (∏ j, P (f j)) - mul8 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, genPt_eq_eqGt_inl, ← map_pow, x5]
      rw [h15, h16] at hT
      have hmul := mul_mem_mul_wtLE_one hT (pow_mem_wtLE_dep hD (n + a))
      rw [mul_right_comm (D ^ _), ← pow_add] at hmul
      refine relSpan_mul_wtLE_one _ (by omega) ?_ hmul
      have : b + n * N * b + (a + n) * N ≤ k' := by omega
      have h2 : ((b + n * N * b + (a + n) * N : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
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
      rw [mul_add, add_sub_add_comm, mul_add]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      rw [mul_smul_comm, ← smul_sub, mul_smul_comm]
      exact Submodule.smul_mem _ c h₁
  ·
    set Y : AlgEqGt K n (α ⊕ β) := ∑ i, eqGt10 p K n Sum.inl (A i) * P i with h17
    have h18 : Y ^ a =
        ∑ f : Fin a → Fin m, eqGt10 p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [h17, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => eqGt10 p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib, map_prod]
    have x8 : field11 p K n den num ((D * H) ^ a - Y ^ a) := field_pow_sub_pow a hY
    have h19 : Y ∈ wtLE p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_wtLE_dep_add (h11 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have x9 : (D * H) ^ a - Y ^ a ∈ wtLE p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_wtLE_dep3 (pow_mem_wtLE_dep (mul_mem_wtLE_dep_add hD hH) a) ?_)
        (mem_wtLE_dep3 (pow_mem_wtLE_dep h19 a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := x7 b _ hb1 x9 x8
    rw [h15] at hT
    have h20 : (D * H) ^ a = eqGt10 p K n Sum.inl
        (((eval₂HomMapAlgebraMap p K (genPt p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) *
          inclOf p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (h6 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename,
        ← eval₂HomMapAlgebraMapEqGt_eq_eqGt_inl]
      rfl
    have h22 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), h20, x5, x6, ← h20]
    have hTY : T (Y ^ a) =
        ∑ f : Fin a → Fin m, eqGt10 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [h18, map_sum]
      exact Finset.sum_congr rfl fun f _ => x5 _ _
    have heq : D ^ (n * (b - 1) + (n + a)) * H ^ a = D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
        ∑ f : Fin a → Fin m,
          D ^ (n * (b - 1)) * (eqGt10 p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) := by
      rw [map_sub, h22, hTY, mul_sub, Finset.mul_sum]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        Arithmetic2.relSpan p K n k' (eval₂HomMapAlgebraMapEqGtGenPtInl p K n den num) * wtLE p _ K 1 k' ≤ (𝒳 ⊔ _) * _) ?_
      refine relSpan_mul_wtLE_one _ (by omega) ?_ hT
      have : b + n * N * b ≤ k' := by omega
      exact_mod_cast this
    · rw [← mul_assoc, mul_comm (D ^ (n * (b - 1)) * _) (T _)]
      refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (Submodule.subset_span ⟨f, rfl⟩)) ?_
      refine mem_wtLE_dep3 (mul_mem_wtLE_dep_add (pow_mem_wtLE_dep hD _)
        (h11 _ _ (prod_mem_wtLE_mul _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : ((n * (b - 1) * N + a * k : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : _ ≤ k')
      push_cast at h3 ⊢
      linarith

end ExplicitBounds2.NSDominates.FieldCharImpAlgOfSize
