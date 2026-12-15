import Arithmetic.ExplicitBounds.RothTheorem.DefMapAlgebraFact
import Arithmetic.CoreLib.JetTheory.InclOfDepMemWtEq
import Arithmetic.CoreLib.JetTheory.WdegOneBotBotEq

section

noncomputable section
namespace ExplicitBounds2.RothTheorem2
open Arithmetic2 Arithmetic2.Roth2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial

private theorem mem_wtLE {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} {P : Alg K dep} (hP : P ∈ wtEq p dep K ω γ) (h : γ ≤ γ') : P ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtEq_dep_iff.1 hP a ha).le.trans h

private theorem mem_wtLE_dep {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {ω : ι → ℝ}
    {γ γ' : ℝ} {P : Alg K dep} (hP : P ∈ wtLE p dep K ω γ) (h : γ ≤ γ') : P ∈ wtLE p dep K ω γ' :=
  mem_wtLE_dep_iff.2 fun a ha => (mem_wtLE_dep_iff.1 hP a ha).trans h

private def castSuccOneTheorem (n : ℕ) (v : VarT (defMapAlgebraFact n)) : VarT (fun _ : Fin 3 => n) :=
    ⟨(Fin.castSucc v.1.1, v.1.2), v.2⟩

private theorem injective_castSucc (n : ℕ) : Function.Injective (castSuccOneTheorem n) := by
  rintro ⟨⟨i, j⟩, fn94⟩ ⟨⟨i', j'⟩, hw⟩ h
  have h1 : (Fin.castSucc i, j) = (Fin.castSucc i', j') := congrArg Subtype.val h
  have hi : i = i' := Fin.castSucc_injective _ (congrArg Prod.fst h1)
  have hj : j = j' := congrArg Prod.snd h1
  subst hi hj
  rfl

private theorem renameEq_mem_wtLE_fin {p : ℕ} [Fact p.Prime] {n : ℕ} {γ : ℝ}
    {P : Alg (ModP.Fbar p) (defMapAlgebraFact n)}
    (hP : P ∈ wtLE p (defMapAlgebraFact n) (ModP.Fbar p) 1 γ) :
    renameEqGtCastSuccOne p n P ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 γ := by
  refine mem_wtLE_dep_iff.2 fun a ha => ?_
  have hs : (renameEqGtCastSuccOne p n P).support = Finset.image
      (Finsupp.mapDomain (castSuccOneTheorem n)) P.support :=
    support_rename_of_injective (injective_castSucc n)
  rw [hs] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  have h8 : wdeg p (1 : Fin 3 → ℝ) (Finsupp.mapDomain (castSuccOneTheorem n) b) = wdeg p (1 : Fin 2 → ℝ) b := by
    simp only [wdeg, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index
        (h := fun (i : VarT (fun _ : Fin 3 => n)) (c : ℕ) => c • ((1 : Fin 3 → ℝ) i.1.1 * varWt p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    rfl
  rw [h8]
  exact mem_wtLE_dep_iff.1 hP b hb

private theorem inclOf_eq3 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    (l : ι)
    (hl : 0 < dep l) : inclOf p dep K (X l) = X (⟨(l, 0), hl⟩ : VarT dep) ^ p ^ (dep l - 1) := by
  rw [inclOf, aeval_X]
  exact congrArg (· ^ p ^ (dep l - 1))
      (AuxPoly.genPt_one_coeff_one_eq (p := p) (A := K) (⟨(l, 0), hl⟩ : VarT dep))

private theorem renameEq_inclOf_defMap_fbar_eq_inclOf_fin {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    (g : MvPolynomial (Fin 2) (ModP.Fbar p)) :
    renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) g) =
      inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (rename Fin.castSucc g) := by
  have h6 : 0 < n := hn
  have h : (renameEqGtCastSuccOne p n).comp (inclOf p (defMapAlgebraFact n) (ModP.Fbar p)) =
      (inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p)).comp (rename Fin.castSucc) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, inclOf_eq3 i h6, inclOf_eq3
        (Fin.castSucc i) h6]
    exact (map_pow (renameEqGtCastSuccOne p n) _ _).trans
        (congrArg (· ^ p ^ (n - 1)) (rename_X (castSuccOneTheorem n) _))
  exact DFunLike.congr_fun h g

private theorem wdeg_single_eq_mul_one_mul_varWt {ι : Type} {p : ℕ} {dep : ι → ℕ} (ω : ι → ℝ) (v : VarT dep) (m : ℕ) :
    wdeg p ω (Finsupp.single v m) = m * (ω v.1.1 * varWt p v) := by
  rw [wdeg, Finsupp.weight_apply,
    Finsupp.sum_single_index (h := fun (i : VarT dep) (c : ℕ) => c • (ω i.1.1 * varWt p i))
        (zero_smul _ _), nsmul_eq_mul]

private theorem inclOf_fin_eq_gt {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) (ω : Fin 3 → ℝ)
    (l : Fin 3) :
    inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X l) ∈ wtEq p (fun _ : Fin 3 => n)
            (ModP.Fbar p) ω (ω l) := by
  have h6 : 0 < n := hn
  have hb : inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X l) =
      monomial (Finsupp.single (⟨(l, 0), h6⟩ : VarT (fun _ : Fin 3 => n)) (p ^ (n - 1))) 1 := by
    rw [inclOf_eq3 l h6]
    exact X_pow_eq_monomial
  refine mem_wtEq_dep_iff.2 fun a ha => ?_
  rw [hb] at ha
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  refine (wdeg_single_eq_mul_one_mul_varWt ω _ _).trans ?_
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]
    congr 1
    omega
  show ((p ^ (n - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) = ω l
  rw [Nat.cast_pow, zero_add, pow_one, hpn]
  field_simp

private theorem inclOf_defMap_fbar_mem {p : ℕ} [Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) {g : MvPolynomial (Fin 2) (ModP.Fbar p)}
    {m : ℕ} (hg : g.totalDegree ≤ m) : inclOf p (defMapAlgebraFact n) (ModP.Fbar p) g ∈ wtLE p (defMapAlgebraFact n)
        (ModP.Fbar p) 1 m := by
  rw [← sum_homogeneousComponent g, map_sum]
  refine Submodule.sum_mem _ fun i hi => mem_wtLE
    (inclOf_dep_mem_wtEq (fun _ => hn) (homogeneousComponent_isHomogeneous i g)) ?_
  have := Finset.mem_range.1 hi
  exact_mod_cast (by omega : i ≤ m)

private theorem mul_le_mul6 {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A]
    {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

private theorem mul_mem_mul_wtLE_fin_eq_gt {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    {M : Submodule K (Alg K fun _ : Fin 3 => n)} {a b : ℝ} {N c : Alg K fun _ : Fin 3 => n}
    (hN : N ∈ M * wtLE p (fun _ : Fin 3 => n) K 1 a) (hc : c ∈ wtLE p (fun _ : Fin 3 => n) K 1 b) :
    N * c ∈ M * wtLE p (fun _ : Fin 3 => n) K 1 (a + b) := by
  have h : M * wtLE p (fun _ : Fin 3 => n) K 1 a * wtLE p (fun _ : Fin 3 => n) K 1 b ≤
      M * wtLE p (fun _ : Fin 3 => n) K 1 (a + b) := by
    rw [mul_assoc]
    exact mul_le_mul6 le_rfl (Submodule.mul_le.2 fun x hx y hy => mul_mem_wtLE_dep_add hx hy)
  exact h (Submodule.mul_mem_mul hN hc)

private theorem relSpan_le_relSpan2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : WittPt p Unit (Alg K fun _ : Fin 3 => n)) (h : k ≤ k') : relSpan p K n k r ≤ relSpan p K n k' r := by
  refine Submodule.map_mono (inf_le_inf_left _ fun x hx => mem_wtLE_dep hx ?_)
  exact_mod_cast h

theorem inclOf_fin_eq_gt_fbar_zero_mul (hB : FieldMvPolynomialFin) {p : ℕ} [Fact p.Prime] {n k K e H δ : ℕ}
    {c lam s γ₀ : ℝ}
    {F : MvPolynomial (Fin 2) ℤ} {Q : Alg (ModP.Fbar p) (defMapAlgebraFact n)}
        {f : MvPolynomial (Fin 2) (ModP.Fbar p)}
    {τ : Fin 3 → ℝ} (hn : 1 ≤ n) (h8 : f ≠ 0) (hf : f.IsHomogeneous δ) (hδ : δ + K ≤ H)
        (hk : 5 * H + e ≤ k)
    (hQ : Q ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 e)
        (h9 : inclOf p (defMapAlgebraFact n) (ModP.Fbar p) f ∈ spanAbsExistsMonDep p c Q)
    (h0 : ∀ I : Mon (defMapAlgebraFact n), wdeg p 1 I ≤ c →
      ∃ P ∈ null p (ModP.Fbar p) n k (aevalGenPtFin p n F) τ (absZeroEqGtAbs γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 j f)) ^ absZeroEqGtZero K
          (3 * H) j f) 1,
        renameEqGtCastSuccOne p n
            (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q) - P ∈
          relSpan p (ModP.Fbar p) n (K + e) (aevalGenPtFin p n F) * wtLE p (fun _ : Fin 3 => n)
              (ModP.Fbar p) 1 (K + e))
    (h10 : τ 0 ≤ (1 + s) * lam) (hτ1 : τ 1 ≤ (1 + s) * lam) :
    inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 0 * X 1) ^ (2 * H) ∈
      null p (ModP.Fbar p) n k (aevalGenPtFin p n F) τ (absZeroEqGtAbs γ₀ (lam * (4 * H * (1 + s))))
          (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 j f)) ^ absZeroEqGtZero K
          (3 * H) j f) 2 := by
  have h11 : (5 * H + e : ℝ) ≤ k := by exact_mod_cast hk
  have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have h14 : ∀ ω : Fin 3 → ℝ, inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 0 * X 1) ^ (2 * H) ∈
      wtEq p (fun _ : Fin 3 => n) (ModP.Fbar p) ω (((2 * H : ℕ) : ℝ) * (ω 0 + ω 1)) := fun ω => by
    rw [map_mul]
    exact pow_mem_wtEq_dep_mul (mul_mem_wtEq_dep (inclOf_fin_eq_gt hn ω 0) (inclOf_fin_eq_gt hn ω 1)) _
  have core : ∀ a : MvPolynomial (Fin 2) (ModP.Fbar p), a.totalDegree ≤ 4 * H →
      renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (a * (X 1 ^ (H - δ) * f))) ∈
        (relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) ⊔
          null p (ModP.Fbar p) n k (aevalGenPtFin p n F) τ (absZeroEqGtAbs γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 j f)) ^ absZeroEqGtZero
              K (3 * H) j f) 1) *
          wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 k := by
    intro a ha
    have hfe : inclOf p (defMapAlgebraFact n) (ModP.Fbar p) f ∈ wtEq p (defMapAlgebraFact n) (ModP.Fbar p) 1 δ :=
      inclOf_dep_mem_wtEq (fun _ => hn) hf
    have h15 := mem_span_abs_exists hQ hfe h9
    set c₀ := inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1 ^ (H - δ) * a) with hc₀
    have heq : inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (a * (X 1 ^ (H - δ) * f)) = c₀ * inclOf p (defMapAlgebraFact n)
        (ModP.Fbar p) f := by
      rw [hc₀, ← map_mul]
      congr 1
      ring
    rw [heq]
    generalize inclOf p (defMapAlgebraFact n) (ModP.Fbar p) f = B at h15 ⊢
    induction h15 using Submodule.span_induction with
    | zero => rw [mul_zero c₀, map_zero (renameEqGtCastSuccOne p n)]; exact Submodule.zero_mem _
    | add x y _ _ hx hy
        => rw [mul_add c₀ x y, map_add (renameEqGtCastSuccOne p n)]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx
        => rw [mul_smul_comm r c₀ x, map_smul
        (renameEqGtCastSuccOne p n)]; exact Submodule.smul_mem _ r hx
    | mem x hx =>
      obtain ⟨I, hI, A, hA, rfl⟩ := hx
      obtain ⟨P, hP, hR⟩ := h0 I hI
      set C := renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1 ^ (H - δ - K) * a) * A)
          with hC
      have h16 : (X 1 : MvPolynomial (Fin 2) (ModP.Fbar p)) ^ (H - δ) = X 1 ^ K * X 1 ^
          (H - δ - K) := by
        rw [← pow_add]
        congr 1
        omega
      have hsplit : renameEqGtCastSuccOne p n (c₀ * (D p (ModP.Fbar p) I Q * A)) =
          renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q)
              * C := by
        rw [hC, ← map_mul (renameEqGtCastSuccOne p n), hc₀, h16]
        refine congrArg (renameEqGtCastSuccOne p n) ?_
        simp only [map_mul, map_pow]
        ring
      have h17 : C ∈ wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 ((5 * H - K : ℕ) : ℝ) := by
        refine renameEq_mem_wtLE_fin
            (mem_wtLE_dep (mul_mem_wtLE_dep_add (inclOf_defMap_fbar_mem hn (m := H - δ - K + 4 * H) ?_) hA) ?_)
        · exact (totalDegree_mul _ _).trans (add_le_add (totalDegree_X_pow _ _).le ha)
        · rw [← Nat.cast_add]
          exact Nat.cast_le.2 (by omega)
      rw [hsplit, ← sub_add_cancel
          (renameEqGtCastSuccOne p n
          (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X 1) ^ K * D p (ModP.Fbar p) I Q)) P,
        add_mul _ P C]
      refine Submodule.add_mem _ ?_ ?_
      · have h1 := mul_mem_mul_wtLE_fin_eq_gt hR h17
        have h2 : relSpan p (ModP.Fbar p) n (K + e) (aevalGenPtFin p n F) * wtLE p
            (fun _ : Fin 3 => n) (ModP.Fbar p) 1
            ((K : ℝ) + e + ((5 * H - K : ℕ) : ℝ)) ≤
            relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) * wtLE p (fun _ : Fin 3 => n)
                (ModP.Fbar p) 1 k :=
          mul_le_mul6 (relSpan_le_relSpan2 _ (by omega)) fun x hx => mem_wtLE_dep hx (by
            have : K + e + (5 * H - K) ≤ k := by omega
            exact_mod_cast this)
        exact mul_le_mul6 le_sup_left le_rfl (h2 h1)
      · refine Submodule.mul_mem_mul (Submodule.mem_sup_right hP) (mem_wtLE_dep h17 ?_)
        have : 5 * H - K ≤ k := by omega
        exact_mod_cast this
  obtain ⟨⟨a, b, ha, hb, hab⟩, ⟨a', b', ha', hb', hab'⟩⟩ := hB (ModP.Fbar p) f δ H h8 hf
      (by omega)
  have place : ∀ (w : Fin 2) (a b : MvPolynomial (Fin 2) (ModP.Fbar p)), a.totalDegree ≤ 4 * H →
      b.totalDegree ≤ 4 * H → (X 0 * X 1) ^ (2 * H) = a * (X 1 ^ (H - δ) * f) + b * X w ^ (3 * H) →
      inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 0 * X 1) ^ (2 * H) ∈
        (Submodule.span
            (ModP.Fbar p)
            {inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X (Fin.castSucc w)) ^ (3 * H)} ⊔
          relSpan p (ModP.Fbar p) n k (aevalGenPtFin p n F) ⊔
          null p (ModP.Fbar p) n k (aevalGenPtFin p n F) τ (absZeroEqGtAbs γ₀ (lam * (4 * H * (1 + s))))
              (fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 j f)) ^ absZeroEqGtZero
              K (3 * H) j f) 1) *
          wtLE p (fun _ : Fin 3 => n) (ModP.Fbar p) 1 k := by
    intro w a b ha hb hw
    have hE : inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 0 * X 1) ^ (2 * H) =
        renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (a * (X 1 ^ (H - δ) * f))) +
          inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X (Fin.castSucc w)) ^ (3 * H) *
            renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) b) := by
      have e1 : inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X 0 * X 1) ^ (2 * H) =
          renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) ((X 0 * X 1) ^ (2 * H))) := by
        rw [renameEq_inclOf_defMap_fbar_eq_inclOf_fin hn]
        simp
      have e2 : renameEqGtCastSuccOne p n (inclOf p (defMapAlgebraFact n) (ModP.Fbar p) (X w ^ (3 * H))) =
          inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X (Fin.castSucc w)) ^ (3 * H) := by
        rw [renameEq_inclOf_defMap_fbar_eq_inclOf_fin hn]
        simp
      rw [e1, hw, map_add, map_add, map_mul (inclOf p (defMapAlgebraFact n) (ModP.Fbar p)) b, map_mul
          (renameEqGtCastSuccOne p n), e2]
      ring
    rw [hE]
    refine Submodule.add_mem _
        (mul_le_mul6 (sup_le_sup_right le_sup_right _) le_rfl (core a ha)) ?_
    refine Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (renameEq_mem_wtLE_fin (mem_wtLE_dep (inclOf_defMap_fbar_mem hn hb) ?_))
    have : 4 * H ≤ k := by omega
    exact_mod_cast this
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
  · refine mem_wtLE (h14 1) ?_
    simp only [Pi.one_apply]
    push_cast
    nlinarith
  · refine mem_wtLE (h14 τ) ?_
    show ((2 * H : ℕ) : ℝ) * (τ 0 + τ 1) ≤ lam * (4 * H * (1 + s))
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h10 hτ1) (by positivity : (0 : ℝ) ≤ 2 * H)]
  · refine (Submodule.mem_iInf _).2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have h := place 0 a' b' ha' hb' hab'
      have hU : inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p)
          (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 1 0)) ^
          absZeroEqGtZero K (3 * H) 1 0 = inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X (Fin.castSucc 0)) ^
              (3 * H) := by
        show inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p)
            (MvPolynomial.map (Int.castRingHom _) (X 0)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h
    · have h := place 1 a b ha hb hab
      have hU : inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p)
          (MvPolynomial.map (Int.castRingHom _) (absZeroEq3 1 1)) ^
          absZeroEqGtZero K (3 * H) 1 1 = inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p) (X (Fin.castSucc 1)) ^
              (3 * H) := by
        show inclOf p (fun _ : Fin 3 => n) (ModP.Fbar p)
            (MvPolynomial.map (Int.castRingHom _) (X 1)) ^ (3 * H) = _
        rw [map_X]
        rfl
      rw [← hU] at h
      exact h

end ExplicitBounds2.RothTheorem2
