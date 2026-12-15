module
public import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
public import Arithmetic.CoreLib.JetTheory.WeightEqGt
import Arithmetic.CoreLib.JetTheory.AbsUnivEqAbs

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet
open MvPolynomial

section count
variable {σ : Type} [Fintype σ] {w : σ → ℝ}

theorem imp_abs_weight_le_finite (hw : ∀ v, 0 < w v) (T : ℝ) : {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite :=
  NSAbs.imp_abs_weight_le hw T

theorem pow_card_div_card (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 < T) :
    T ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) ≤
      {a : σ →₀ ℕ | Finsupp.weight w a < T}.ncard := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := NSAbs.pow_card_le_factorial hw Finset.univ T hT
  rw [NSAbs.abs_univ_eq_abs, Finset.card_univ] at h
  rwa [div_le_iff₀' (by positivity)]

theorem mul_le6 (hw : ∀ v, 0 < w v) {T : ℝ} (hT : 0 ≤ T) :
    ({a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.ncard : ℝ) ≤
      (T + ∑ v, w v) ^ Fintype.card σ / ((Fintype.card σ).factorial * ∏ v, w v) := by
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have h := NSAbs.factorial_mul_prod_mem_of_zero_le hw Finset.univ T hT
  rw [NSAbs.abs_univ_eq_abs, Finset.card_univ] at h
  rwa [le_div_iff₀' (by positivity)]
end count

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

def oneOneSubOne (v : VarT dep) : VarT dep := ⟨(v.1.1, dep v.1.1 - 1 - v.1.2), by have := v.2; dsimp only; omega⟩

omit [Fintype ι] [DecidableEq ι] in
theorem oneOne_eq (v : VarT dep) : oneOneSubOne (oneOneSubOne v) = v := by
  refine Subtype.ext (Prod.ext rfl ?_)
  have := v.2
  show dep v.1.1 - 1 - (dep v.1.1 - 1 - v.1.2) = v.1.2
  omega

private theorem weight_mapDomain_eq_eq {σ τ : Type} (w : τ → ℝ) (f : σ → τ) (a : σ →₀ ℕ) :
    Finsupp.weight w (a.mapDomain f) = a.sum fun v c => c • w (f v) :=
  Finsupp.sum_mapDomain_index (h := fun v (c : ℕ) => c • w v) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

omit [Fintype ι] [DecidableEq ι] in
theorem weightEq_mapDomain_oneOne_eq (ω : ι → ℝ) (a : Mon dep) : weightEqGt p ω (a.mapDomain oneOneSubOne) = wdeg p ω a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine (weight_mapDomain_eq_eq _ oneOneSubOne a).trans (Finset.sum_congr rfl fun v _ => congrArg (a v • ·) ?_)
  have fn94 : dep v.1.1 = v.1.2 + 1 + (dep v.1.1 - 1 - v.1.2) := by have := v.2; omega
  show ω v.1.1 / (p : ℝ) ^ (dep v.1.1 - 1 - v.1.2) = ω v.1.1 * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1)
  conv_rhs => rw [fn94, pow_add _ (v.1.2 + 1)]
  field_simp

omit [Fintype ι] [DecidableEq ι] in
private theorem mon_dep_abs_wdeg_ncard_eq_mon (ω ω' : ι → ℝ) (P : ℝ → ℝ → Prop) :
    {a : Mon dep | P (wdeg p ω a) (wdeg p ω' a)}.ncard = {a : Mon dep | P (weightEqGt p ω a) (weightEqGt p ω' a)}.ncard := by
  have hinv : ∀ a : Mon dep, (a.mapDomain oneOneSubOne).mapDomain oneOneSubOne = a := fun a => by
    rw [← Finsupp.mapDomain_comp, show (oneOneSubOne ∘ oneOneSubOne : VarT dep → VarT dep) = id from funext oneOne_eq, Finsupp.mapDomain_id]
  refine Set.ncard_congr (fun a _ => a.mapDomain oneOneSubOne) (fun a ha => ?_) (fun a b _ _ h => ?_) fun b hb => ?_
  · simpa only [Set.mem_ofPred_eq, weightEq_mapDomain_oneOne_eq] using ha
  · rw [← hinv a, h, hinv]
  · refine ⟨b.mapDomain oneOneSubOne, ?_, hinv b⟩
    simpa only [Set.mem_ofPred_eq, ← weightEq_mapDomain_oneOne_eq, hinv] using hb

private theorem finrank_restrictSupport_eq_ncard {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)

private theorem restrictSupport_eq_restrictSupport_inter {σ : Type} (s t : Set (σ →₀ ℕ)) :
    restrictSupport K s ⊓ restrictSupport K t = restrictSupport K (s ∩ t) :=
  Submodule.ext fun _ => Set.subset_inter_iff.symm

omit [DecidableEq ι] in
private theorem mon_dep_abs_wdeg_one_lt_finite (N : ℝ) : {a : Mon dep | wdeg p 1 a < N}.Finite :=
  (mon_dep_abs_wdeg (p := p) N).subset fun a (ha : wdeg p 1 a < N) => ha.le

omit [DecidableEq ι] in
private theorem finrank_truncJets_dep_add (N : ℝ) (M : Submodule K (Alg K dep)) :
    Module.finrank K ↥(TruncJets p dep K N ⊓ M) + Module.finrank K (annih p dep K N M) = Module.finrank K (TruncJets p dep K N) := by
  rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq _

omit [DecidableEq ι] in
private theorem finrank_annih_dep_eq {N : ℝ} {M : Submodule K (Alg K dep)} {s : Set (Mon dep)}
    (h : Module.finrank K ↥(TruncJets p dep K N ⊓ M) = Module.finrank K ↥(TruncJets p dep K N ⊓ restrictSupport K s)) :
    Module.finrank K (annih p dep K N M) = ({a : Mon dep | wdeg p 1 a < N} \ s).ncard := by
  have h₁ := finrank_truncJets_dep_add (p := p) N M
  have h₂ := Set.ncard_inter_add_ncard_sdiff_eq_ncard _ s (mon_dep_abs_wdeg_one_lt_finite (p := p) (dep := dep) N)
  have h₃ : TruncJets p dep K N ⊓ restrictSupport K s = restrictSupport K ({a : Mon dep | wdeg p 1 a < N} ∩ s) :=
    restrictSupport_eq_restrictSupport_inter _ _
  have h₄ : Module.finrank K (TruncJets p dep K N) = {a : Mon dep | wdeg p 1 a < N}.ncard := finrank_restrictSupport_eq_ncard _
  rw [h, h₃, h₄, finrank_restrictSupport_eq_ncard] at h₁
  omega

private theorem finrank_comap_eq_finrank {V : Type} [AddCommGroup V] [Module K V] {f g : V →ₗ[K] V}
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) {U : Submodule K V} (hf : ∀ x ∈ U, f x ∈ U)
    (hg : ∀ x ∈ U, g x ∈ U) (M : Submodule K V) :
    Module.finrank K ↥(U ⊓ M.comap f) = Module.finrank K ↥(U ⊓ M) := by
  have h : (U ⊓ M.comap f).map f = U ⊓ M := by
    apply le_antisymm
    · rintro _ ⟨x, ⟨h₁, h₂⟩, rfl⟩
      exact ⟨hf x h₁, h₂⟩
    · rintro x ⟨h₁, h₂⟩
      exact ⟨g x, ⟨hg x h₁, show f (g x) ∈ M from (hfg x).symm ▸ h₂⟩, hfg x⟩
  rw [← h]
  exact (Submodule.equivMapOfInjective f (Function.LeftInverse.injective hgf) _).finrank_eq

private theorem finrank_truncJets_dep_comap (N : ℝ) (y : WittPt p ι K) (M : Submodule K (Alg K dep)) :
    Module.finrank K ↥(TruncJets p dep K N ⊓ M.comap (translate dep K y).toLinearMap) = Module.finrank K ↥(TruncJets p dep K N ⊓ M) := by
  have hinv : ∀ (z z' : WittPt p ι K), z + z' = 0 → ∀ Q, translate dep K z (translate dep K z' Q) = Q := fun z z' h Q => by
    rw [← translate_dep_add_eq, h, translate_dep_zero_wittPt, AlgHom.id_apply]
  exact finrank_comap_eq_finrank (g := (translate dep K (-y)).toLinearMap) (hinv _ _ (add_neg_cancel y))
    (hinv _ _ (neg_add_cancel y)) (fun _ => translate_dep_mem_wtLT (fun _ => zero_le_one) y)
    (fun _ => translate_dep_mem_wtLT (fun _ => zero_le_one) (-y)) M

theorem finrank_wtLT_dep_one (N : ℝ) :
    Module.finrank K (wtLT p dep K 1 N) = {a : Mon dep | wdeg p 1 a < N}.ncard :=
  finrank_restrictSupport_eq_ncard _

theorem finrank_truncDual_dep_eq_dep (N : ℝ) :
    Module.finrank K (TruncDual p dep K N) = {a : Mon dep | weightEqGt p 1 a < N}.ncard := by
  rw [Subspace.dual_finrank_eq, finrank_wtLT_dep_one]
  exact mon_dep_abs_wdeg_ncard_eq_mon 1 1 fun x _ => x < N

theorem finrank_annih_dep_vanishAt (N : ℝ) (y : WittPt p ι K) {ω : ι → ℝ} (θ : ℝ) :
    Module.finrank K (annih p dep K N (vanishAt dep K y ω θ)) =
      {a : Mon dep | weightEqGt p 1 a < N ∧ weightEqGt p ω a ≤ θ}.ncard := by
  refine (finrank_annih_dep_eq (s := {a | θ < wdeg p ω a}) (finrank_truncJets_dep_comap N y _)).trans ?_
  rw [← mon_dep_abs_wdeg_ncard_eq_mon 1 ω fun x x' => x < N ∧ x' ≤ θ]
  congr 1
  ext a
  simp

theorem finrank_annih_dep_wtLT (N : ℝ) (τ : ι → ℝ) (γ : ℝ) :
    Module.finrank K (annih p dep K N (wtLT p dep K τ γ)) =
      {a : Mon dep | weightEqGt p 1 a < N ∧ γ ≤ weightEqGt p τ a}.ncard := by
  refine (finrank_annih_dep_eq (s := {a | wdeg p τ a < γ}) rfl).trans ?_
  rw [← mon_dep_abs_wdeg_ncard_eq_mon 1 τ fun x x' => x < N ∧ γ ≤ x']
  congr 1
  ext a
  simp

theorem div_pow_card_varT {θ N : ℝ} (hθ : 0 < θ) (hN : 0 < N) (hb : (Fintype.card (VarT dep) : ℝ) ≤ N) :
    (θ / 2) ^ Fintype.card (VarT dep) * Module.finrank K (TruncDual p dep K N) ≤
      Module.finrank K (wtLT p dep K 1 (θ * N)) := by
  let w : VarT dep → ℝ := fun v => (1 : ι → ℝ) v.1.1 * varWt p v
  have hw : ∀ v, 0 < w v := fun v => mul_pos one_pos (zero_lt_varWt v)
  have hP : 0 < ∏ v, w v := Finset.prod_pos fun v _ => hw v
  have hS : ∑ v, w v ≤ N := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => ?_) (by simpa using hb)
    exact (one_mul _).trans_le (varWt_le_one v)
  have hS0 : 0 ≤ ∑ v, w v := Finset.sum_nonneg fun v _ => (hw v).le
  have up : ({a : Mon dep | wdeg p 1 a < N}.ncard : ℝ) ≤
      (2 * N) ^ Fintype.card (VarT dep) / ((Fintype.card (VarT dep)).factorial * ∏ v, w v) := by
    have h₁ : {a : Mon dep | wdeg p 1 a < N}.ncard ≤ {a : Mon dep | Finsupp.weight w a ≤ N}.ncard :=
      Set.ncard_le_ncard (fun a (ha : wdeg p 1 a < N) => ha.le) (imp_abs_weight_le_finite hw N)
    refine (Nat.cast_le.mpr h₁).trans ((mul_le6 hw hN.le).trans ?_)
    gcongr
    linarith
  rw [Subspace.dual_finrank_eq, finrank_wtLT_dep_one, finrank_wtLT_dep_one]
  refine le_trans ?_ (pow_card_div_card hw (mul_pos hθ hN))
  refine (mul_le_mul_of_nonneg_left up (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, ← mul_pow]
  congr 2
  ring

end CoreLib.JetTheory.Jet
