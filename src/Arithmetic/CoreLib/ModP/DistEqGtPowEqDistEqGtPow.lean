module

public import Arithmetic.CoreLib.ModP.IsUniformPairedEqGtAddMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone

theorem inner__bigSum_univ_bigSum_of_exists_set {K : Type} [Field K] {W : FieldSystem K} [W.IsDense] {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, Omega → Γ α} (h : LocAndPrOf Z) {𝒦 : σ → Set W.M.F} (flat : ∀ α, ZeroMemSmulGeZero (𝒦 α))
    (hN : ∀ α, ∀ x ∈ 𝒦 α, InPolar x ∧ DependsOnRV (Z α) x) : ∃ ℒ : Set W.M.F, ZeroMemSmulGeZero ℒ ∧ (∀ α, 𝒦 α ⊆ ℒ) ∧
      (∀ x ∈ ℒ, InPolar x ∧ DependsOnRV (fun ω α => Z α ω) x) ∧ ∀ x x' : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) → (∀ α, x' α ∈ 𝒦 α) →
        inner_ (bigSum Finset.univ x) (bigSum Finset.univ x') = ∑ α, inner_ (x α) (x' α) := by
  classical
  obtain ⟨Z', -, ind⟩ := isUniform_and_indep_of_exists_omega Unit (Loc.piProd h.1)
  have prod := fun {x x' : σ → W.M.F} (hx : ∀ α, x α ∈ 𝒦 α) (hx' : ∀ α, x' α ∈ 𝒦 α) =>
    inPolar_bigSum_univ_and_dist_bigSum_univ h ind.symm (fun α => (flat α).zeroZero2) hN hx hx' (zeroZero_abs_dependsOnRV_and Z').1.zero (zeroZero_abs_dependsOnRV_and Z').1.zero
  simp only [zero_eq, inner__zero_eq_zero4, add_zero] at prod
  refine ⟨{y | ∃ x : σ → W.M.F, (∀ α, x α ∈ 𝒦 α) ∧ y = bigSum Finset.univ x}, ⟨?_, ?_, ?_, ?_⟩, fun α x hx => ?_, ?_,
    fun x x' hx hx' => (prod hx hx').2.2.1⟩
  · exact ⟨fun _ => 0, fun α => (flat α).zero, (bigSum_eq_zero2 fun _ _ => rfl).symm⟩
  · rintro c _ ⟨x, hx, rfl⟩
    exact ⟨_, fun α => (flat α).smul c _ (hx α), smul_bigSum_eq_bigSum_eq_gt_smul c _ x⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    exact ⟨_, fun α => (flat α).box _ (hx α) _ (hx' α), (prod hx hx').2.2.2⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ _ ⟨z, hz, rfl⟩
    rw [(prod hx hx').2.2.2, (prod hz fun α => (flat α).box _ (hx α) _ (hx' α)).2.2.1, (prod hz hx).2.2.1,
      (prod hz hx').2.2.1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => (flat α).add _ (hx α) _ (hx' α) _ (hz α)
  · refine ⟨fun β => if β = α then x else 0, fun β => ?_, ?_⟩
    · beta_reduce
      split_ifs with e
      exacts [e ▸ hx, (flat β).zero]
    · rw [(flat α).bigSum_eq3 (Finset.mem_univ α) (by simpa using hx) fun β _ e => ite_eq_right e, ite_eq_left rfl]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(prod hx hx).1, (zeroZero_abs_dependsOnRV_and _).1.bigSum fun α _ => (hN α _ (hx α)).2.mono fun _ _ e => congrFun e α⟩

namespace NSGeneralPosition2
variable {p : ℕ} [Fact p.Prime] {W : ModPSystem p} {D : ImpGeZeroImpOmega W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
  (T : ∀ l : Λ, Zero3 D n η l) {σ : Type} [Fintype σ]

def eqGt3 (E : σ → Omega → ZMod (p ^ n)) (a : σ × Λ × Fin n → ℝ≥0) : W.M.F :=
  bigSum Finset.univ fun α => bigSumUnivFinEqGt T (fun q => a (α, q)) (E α)

theorem eqGt_unit_eq_gt_eq_gt (E : Omega → ZMod (p ^ n)) (a : Unit × Λ × Fin n → ℝ≥0) :
    eqGt3 T (fun _ : Unit => E) a = bigSumUnivFinEqGt T (fun q => a ((), q)) E := by
  rw [eqGt3, Finset.univ_unique, bigSum_eq4]

variable [DecidableEq σ] [W.IsDense] (h : ParMemStruct p η Λ) {E : σ → Omega → ZMod (p ^ n)} (hE : IsUniform fun ω α => E α ω)
include h hE

theorem zeroMem_and_bigSum_mem : ∃ ℒ : Set W.M.F, ZeroMemSmulGeZero ℒ ∧ (∀ α a, bigSumUnivFinEqGt T a (E α) ∈ ℒ) ∧
    (∀ x ∈ ℒ, InPolar x ∧ DependsOnRV (fun ω α => E α ω) x) ∧
    ∀ a b, inner_ (eqGt3 T E a) (eqGt3 T E b) = ∑ α, inner_ (bigSumUnivFinEqGt T (fun q => a (α, q)) (E α))
      (bigSumUnivFinEqGt T (fun q => b (α, q)) (E α)) := by
  obtain ⟨isUniform, ind⟩ := isUniform_eq_gt_iff.1 hE
  obtain ⟨ℒ, flat, sub, hN, prod⟩ :=
    inner__bigSum_univ_bigSum_of_exists_set ind (fun α => zeroMem_cone2 T (isUniform α) h) fun α x hx => inPolar_and_dependsOnRV (isUniform α) h hx
  exact ⟨ℒ, flat, fun α a => sub α (mem62 T _ a), hN, fun a b =>
    prod _ _ (fun α => mem62 T _ _) fun α => mem62 T _ _⟩

theorem eqGt_add_eq_eqGt4 (a b : σ × Λ × Fin n → ℝ≥0) : eqGt3 T E (a + b) = eqGt3 T E a ⊞₂ eqGt3 T E b := by
  obtain ⟨ℒ, flat, mem, -⟩ := zeroMem_and_bigSum_mem T h hE
  rw [eqGt3, eqGt3, eqGt3, ← flat.bigSum_eq_bigSum_eq_gt (fun α _ => mem α _) fun α _ => mem α _]
  exact bigSum_eq_bigSum4 fun α _ => add_eq_add T ((isUniform_eq_gt_iff.1 hE).1 α) h _ _

theorem inner__eqGt_eq_sum (a b : σ × Λ × Fin n → ℝ≥0) : inner_ (eqGt3 T E a) (eqGt3 T E b) =
    ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η := by
  obtain ⟨ℒ, -, -, -, prod⟩ := zeroMem_and_bigSum_mem T h hE
  rw [prod]
  exact Finset.sum_congr rfl fun α _ => inner__bigSum_eq_sum_mul_min_add T ((isUniform_eq_gt_iff.1 hE).1 α) h _ _

theorem eqGt_eq_eqGt_comp {τ : Type} [Fintype τ] (i : τ ↪ σ) {a : σ × Λ × Fin n → ℝ≥0}
    (ha : ∀ q, q.1 ∉ Set.range i → a q = 0) : eqGt3 T E a = eqGt3 T (E ∘ i) fun q => a (i q.1, q.2) := by
  obtain ⟨ℒ, flat, mem, -⟩ := zeroMem_and_bigSum_mem T h hE
  exact flat.bigSum_univ_eq_bigSum i (fun α => mem α _) fun α hα => by
    rw [show (fun q => a (α, q)) = 0 from funext fun q => ha (α, q) hα, zero_eq_zero7]

theorem inPolar_eqGt_and_dependsOnRV (a : σ × Λ × Fin n → ℝ≥0) : InPolar (eqGt3 T E a) ∧ DependsOnRV (fun ω α => E α ω) (eqGt3 T E a) :=
  let ⟨_, flat, mem, hN, _⟩ := zeroMem_and_bigSum_mem T h hE
  hN _ (flat.bigSum_mem fun α _ => mem α _)

theorem eqGt_eq_bigSum_eq {α γ : σ} (e : α ≠ γ) (a : σ × Λ × Fin n → ℝ≥0) : eqGt3 T E a =
    (bigSumUnivFinEqGt T (fun q => a (α, q)) (E α) ⊞₂ bigSumUnivFinEqGt T (fun q => a (γ, q)) (E γ)) ⊞₂
      bigSum ((Finset.univ.erase α).erase γ) fun δ => bigSumUnivFinEqGt T (fun q => a (δ, q)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := zeroMem_and_bigSum_mem T h hE
  flat.bigSum_univ_eq e fun δ => mem δ _

omit h [W.IsDense] in
theorem isUniform_eq_gt5 {α γ : σ} (e : α ≠ γ) : IsUniform (paired (E α) (E γ)) :=
  hE.comp (cardDiv2 ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ γ))
    fun y => ⟨Pi.single α y.1 + Pi.single γ y.2, by simp [e, e.symm]⟩)

omit h [W.IsDense] in
theorem isUniform_eq_gt_update_eq_gt_eq {α γ : σ} (e : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (κ : ZMod (p ^ n)) :
    IsUniform fun ω δ => Function.update E α (fun ω => β * E α ω + κ * E γ ω) δ ω := by
  let f : (σ → ZMod (p ^ n)) →+ σ → ZMod (p ^ n) :=
    { toFun := fun x => Function.update x α (β * x α + κ * x γ)
      map_zero' := by simp
      map_add' := fun x y => funext fun δ => by
        rcases eq_or_ne δ α with rfl | hδ
        · simp only [Function.update_self, Pi.add_apply]; ring
        · simp [hδ] }
  have surj : Function.Surjective f := fun y =>
    ⟨Function.update y α (β⁻¹ * (y α - κ * y γ)), by simp [f, e.symm]⟩
  convert hE.comp (cardDiv2 f surj) using 3 with ω δ
  rcases eq_or_ne δ α with rfl | hδ
  · simp [f]
  · simp [f, hδ]

theorem eqGt_update_eq_gt (a : σ × Λ × Fin n → ℝ≥0) {α γ : σ} (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (i : Fin 2)
    (e : α ≠ γ) (ha : ∀ l m, theorem3 (fun q => a (α, q)) l (m + i) ≤ theorem3 (fun q => a (γ, q)) l m) :
    eqGt3 T (Function.update E α fun ω => β * E α ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E γ ω) a = eqGt3 T E a := by
  have two := isUniform_eq_gt5 hE e
  rw [eqGt_eq_bigSum_eq T h (isUniform_eq_gt_update_eq_gt_eq hE e β _) e, eqGt_eq_bigSum_eq T h hE e, Function.update_self, Function.update_of_ne e.symm,
    struct_zMod_pow_mul_bigSum T h i χ ha _ _ (by simpa using isUniform_eq_gt4 two β 0), bigSum_eq_gt_mul T _ β (isUniform_paired_iff_isUniform.1 two).1]
  refine congrArg _ (bigSum_eq_bigSum4 fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

theorem dist_eqGt_pow_eq_dist_eqGt_pow {Δ : Type} {Z : Omega → Δ} (ind : Indep (fun ω α => E α ω) Z) (a b : σ × Λ × Fin n → ℝ≥0)
    {y y' : W.M.F} (hy : DependsOnRV Z y) (hy' : DependsOnRV Z y') :
    dist (eqGt3 T E a ⊞₂ y) (eqGt3 T E b ⊞₂ y') ^ 2 = dist (eqGt3 T E a) (eqGt3 T E b) ^ 2 + dist y y' ^ 2 :=
  (dist_pow_eq_dist4 ind (inPolar_eqGt_and_dependsOnRV T h hE a).1 (inPolar_eqGt_and_dependsOnRV T h hE b).1 (eqGt_add_eq_eqGt4 T h hE a b ▸ (inPolar_eqGt_and_dependsOnRV T h hE _).1)
    (inPolar_eqGt_and_dependsOnRV T h hE a).2 (inPolar_eqGt_and_dependsOnRV T h hE b).2 hy hy').1

private theorem admissibleWt_and_eqGt_bigSum_univ_eq_gt (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : ∃ (Ξ : W.M.F) (γ : σ → ℕ → ℝ → ℝ≥0),
    (∀ α i, AdmissibleWt p (γ α i)) ∧ Eq7 Ξ (eqGt3 T E a) (bigSum Finset.univ fun α => fn244 D n (γ α) (E α)) := by
  have isUniform := (isUniform_eq_gt_iff.1 hE).1
  cases n with
  | zero =>
    refine ⟨0, 0, fun _ _ => admissibleWt_zero, zero_iff_eq.2 (bigSum_eq_bigSum4 fun α _ => ?_)⟩
    rw [bigSumUnivFinEqGt, fn244, Finset.univ_eq_empty, bigSum_empty_eq_zero, Finset.range_zero, bigSum_empty_eq_zero]
  | succ m =>
    have one : ∀ α, mulSum ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = E α := fun α => funext fun ω => by
      simp [mulSum, Matrix.one_apply]
    have pDigit_zero_one_zMod_pow_add_one : ∀ α i, eqGtPDigit i ((1 : Matrix σ σ (ZMod (p ^ (m + 1)))) α) E = pDigit p i ∘ E α := fun α i => by
      have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow m.succ_ne_zero (by omega)⟩
      have d₀ : pDigit p 0 (0 : ZMod (p ^ (m + 1))) = 0 := by simp [pDigit]
      have d₁ : pDigit p 0 (1 : ZMod (p ^ (m + 1))) = 1 := by simp [pDigit, ZMod.val_one]
      funext ω
      simp [eqGtPDigit, mulSum, Matrix.one_apply, apply_ite (pDigit p 0), d₀, d₁]
    have field44 : ∀ α i, AdmissibleWt p (∑ q : Λ × Fin (m + 1), if i ≤ (q.2 : ℕ) then a (α, q) • windowInd η q.1 else 0) :=
      fun α i => admissibleWt_sum_mem fun q _ => by
        split_ifs
        exacts [(admissibleWt_windowInd _ _).smul _, admissibleWt_zero]
    have := fn282 hE 1 isUnit_one _ field44 (fun α => bigSumUnivFinEqGt T (fun q => a (α, q)) (E α))
      (fun α => by rw [one]; exact (eqvIs_bigSum T h _).eqv.dependsOnRV (isUniform α))
      (fun α => by rw [one]; exact bigSum_eq_gt_sum T (isUniform α) h _) hp
    simp only [pDigit_zero_one_zMod_pow_add_one] at this
    exact ⟨_, _, field44, this⟩

theorem pred_eqGt (hp : 3 ≤ p) (a : σ × Λ × Fin n → ℝ≥0) : Pred42 (eqGt3 T E a) := by
  obtain ⟨Ξ, γ, hγ, imp2⟩ := admissibleWt_and_eqGt_bigSum_univ_eq_gt T h hE hp a
  have digits := isUniform_fin_eq_gt_pDigit_comp hE
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun q : σ × Fin n => pDigit p q.2 ∘ E q.1) digits
  have sub := D.pred_pred_pred_pred hp (E := fun q : σ × Fin n => pDigit p q.2 ∘ E q.1) digits (fun q => γ q.1 q.2) fun q => hγ _ _
  rw [flat.bigSum_univ_eq_bigSum_univ_eq_gt fun q => mem _ q (hγ _ _)] at sub
  rw [bigSum_eq_bigSum4 (u := fun α => fn244 D n (γ α) (E α)) fun α _ =>
    flat.bigSum_range_eq_bigSum2 fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i)] at imp2
  rwa [Pred42, imp2.lawOn.1, imp2.lawOn.2.1]

end NSGeneralPosition2
end CoreLib.ModP
