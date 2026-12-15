module

public import Arithmetic.CoreLib.ModP.BigSumUnivEq
public import Arithmetic.CoreLib.MetricCone.BigSumUnivEqZero

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace CoreLib.ModP
open MetricCone Convexity

section CoordOfEqOne
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → Omega → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem IsUniform.surjective {Z : Omega → Γ} (h : IsUniform Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [prOf, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem IsUniform.isUniform4 {Z Z' : Omega → Γ} (h : IsUniform Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : IsUniform Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (cardDiv _)

theorem isUniform_paired_div_eq (he : IsUniform fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    IsUniform (paired (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (cardDiv (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem indep5 (he : IsUniform fun ω a => e a ω) (P : τ → Prop) {Z : Omega → Δ} {Z' : Omega → Θ}
    (eqGt5 : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (isUniform_paired_iff_isUniform.1 (isUniform_paired_div_eq he P)).2.2.mono (fun ω ω' h => eqGt5 ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem isUniform_eq_gt5 {E₁ E₂ : Omega → Γ} : (IsUniform fun ω α => ![E₁, E₂] α ω) ↔ IsUniform (paired E₁ E₂) := by
  refine ⟨fun h => h.comp (cardDiv (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (cardDiv (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : FieldSystem K} [W.IsDense]
theorem ofRV_eq_bigSum_eq (he : IsUniform fun ω a => e a ω) (s : Finset τ) {Z : Omega → Δ}
    (eqGt5 : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : ofRV W Z = bigSum s fun a => ofRV W (e a) := by
  obtain ⟨isUniform, ind⟩ := isUniform_eq_gt_iff.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := zeroMem_and_mem_and_mem_inPolar (W := W) ind fun a => ⟨inPolar_ofRV3 (isUniform a).1, dependsOnRV_ofRV (isUniform a).1⟩
  have key : ofRV W (fun ω (a : s) => e a ω) = bigSum s fun a => ofRV W (e a) := by
    clear eqGt5
    induction s using Finset.induction_on with
    | empty =>
      rw [bigSum_empty_eq_zero, ← ofRV_eq_gt_eq (W := W) ()]
      exact ofRV_eq_ofRV3 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [bigSum_insert_eq_bigSum flat ha fun b _ => mem b, ← ih, ← (ofRV_paired_eq_ofRV (indep5 he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine ofRV_eq_ofRV3 (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact ofRV_eq_ofRV3 (fun ω ω' h => (eqGt5 ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (eqGt5 ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem inner__ofRV_paired_eq {Z : Omega → Δ} {Z' : Omega → Θ} (h : Indep Z Z') {y : W.M.F} (hy : DependsOnRV Z y) :
    inner_ y (ofRV W (paired Z Z')) = inner_ y (ofRV W Z) ∧ inner_ y (ofRV W Z') = 0 := by
  have zero : InPolar (0 : W.M.F) := fun u _ => (inner__zero_eq_zero4 u).le
  have prod := (dist_pow_eq_dist4 h.symm (inPolar_ofRV3 h.2.1) zero (by simpa using inPolar_ofRV3 h.2.1) (dependsOnRV_ofRV h.2.1)
    (zeroZero_abs_dependsOnRV_and Z').1.zero (dependsOnRV_ofRV h.1) hy).2.1
  refine ⟨?_, by rw [inner__eq_inner_, inner__eq_zero8 h.symm (inPolar_ofRV3 h.2.1) (dependsOnRV_ofRV h.2.1) hy]⟩
  rw [(ofRV_paired_eq_ofRV h).1, eq70, inner__eq_inner_, inner__eq_inner_ y]
  simpa using prod
end CoordOfEqOne

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem truncMod_eq_truncMod_iff_lt_pDigit_eq {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    truncMod p i x = truncMod p i y ↔ ∀ k < i, pDigit p k x = pDigit p k y := by
  refine ⟨fun h k hk => by rw [← pDigit_truncMod_eq_pDigit hk hi, h, pDigit_truncMod_eq_pDigit hk hi], fun h => (bijective_zMod_pow_fin_eq_gt_pDigit i).1 ?_⟩
  funext k
  simp only [pDigit_truncMod_eq_pDigit k.2 hi, h k k.2]

def ofBijectiveSymmFin (a : σ → ZMod (p ^ n)) (E : σ → Omega → ZMod (p ^ n)) : Omega → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit n)).symm fun i : Fin n => eqGtPDigit i a E ω
theorem pDigit_comp_ofBijective_eq (a : σ → ZMod (p ^ n)) (E : σ → Omega → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    pDigit p i ∘ ofBijectiveSymmFin a E = eqGtPDigit i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit n)).apply_symm_apply fun i : Fin n => eqGtPDigit i a E ω) ⟨i, hi⟩

def LeTruncModEq (E L : σ → Omega → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, truncMod p i (E α ω) = truncMod p i (E α ω')) ↔ ∀ α, truncMod p i (L α ω) = truncMod p i (L α ω')

variable [DecidableEq σ] {E L : σ → Omega → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem LeTruncModEq.botEq (h : LeTruncModEq E L) (ω ω' : Omega) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [truncMod_eq2, funext_iff] using h n le_rfl ω ω'
theorem LeTruncModEq.isUniform (h : LeTruncModEq E L) (hE : IsUniform fun ω α => E α ω) : IsUniform fun ω α => L α ω := hE.isUniform4 h.botEq

private theorem eq_iff_sum_mul {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem leTrunc_eq_gt_mulSum (E : σ → Omega → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    LeTruncModEq E fun α => mulSum (g α) E := fun i hi ω ω' => by
  simpa only [truncMod_eq_castHom_pow_dvd_pow_zMod_pow hi, mulSum, map_sum, map_mul] using eq_iff_sum_mul (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem pDigit_zero_eq_castHom_dvd_pow_self (x : ZMod (p ^ (n + 1))) :
    pDigit p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [pDigit]

theorem leTrunc_eq_gt_ofBijective (E : σ → Omega → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    LeTruncModEq E fun α => ofBijectiveSymmFin (g α) E := fun i hi ω ω' => by
  simp only [truncMod_eq_truncMod_iff_lt_pDigit_eq hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (pDigit_comp_ofBijective_eq (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, eqGtPDigit, mulSum, pDigit_zero_eq_castHom_dvd_pow_self, Function.comp_apply] using eq_iff_sum_mul _ hg _ _

theorem isUniform_fin_eq_gt_pDigit_comp (hE : IsUniform fun ω α => E α ω) :
    IsUniform fun ω (a : σ × Fin n) => (pDigit p a.2 ∘ E a.1) ω :=
  hE.comp (cardDiv ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (bijective_zMod_pow_fin_eq_gt_pDigit n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end CoreLib.ModP
