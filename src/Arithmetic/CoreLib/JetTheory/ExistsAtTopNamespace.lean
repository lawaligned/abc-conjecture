module

public import Arithmetic.CoreLib.JetTheory.MeasurableSetInvRange
public import Arithmetic.CoreLib.ModP.MulAddModP
import Arithmetic.CoreLib.JetTheory.AbsExistsImpPeriodicPow

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP NSAbsExistsImp
variable {K : Type} [Field K] {M M' : FinSystem.{0} K} {X : Type} [MeasurableSpace X]

def Pred38 {β : Type} (p D : ℕ) (f : ℝ → β) : Prop := ∀ a, f (a + 1 / (p : ℝ) ^ D) = f a

private theorem Pred38.truncMod_eq3 {β : Type} {p D : ℕ} {f : ℝ → β} (hf : Pred38 p D f) (a : ℝ) : f (truncMod p D a) = f a :=
  truncMod_eq hf a

def Struct66.Pred55 (N : Struct66 M) (p D : ℕ) (c : ℝ) (y : M.F) : Prop :=
  ∀ f : ℝ → K, MeasurableSetInvRange f → Pred38 p D f → Struct55 (N.aux43 f) y y (c / (p : ℝ) ^ D)

namespace Struct66.Pred55
variable {N N' : Struct66 M} {p D : ℕ} {c c' : ℝ} {y y' : M.F}
theorem aux313 (h : N.Pred64 y) : N.Pred55 p D 0 y := fun f _ _ => by
  rw [zero_div]
  exact Struct55.struct_zero fun a => stab_aux2 (h a) f
theorem mono (h : N.Pred55 p D c y) (hc : c ≤ c') : N.Pred55 p D c' y :=
  fun f hf hp => (h f hf hp).mono (div_le_div_of_nonneg_right hc (by positivity))
theorem sub6 (h : N.Pred55 p D c y) : N.sub6.Pred55 p D c y := fun f hf hp => by
  rw [aux_eq_aux_eq_gt_sub]
  refine h _ (hf.comp measurable_neg) fun a => ?_
  rw [← hp (-(a + _)), neg_add, neg_add_cancel_right]
theorem box (h : N.Pred55 p D c y) (h' : N.Pred55 p D c' y') : N.Pred55 p D (c + c') (y ⊞₂ y') := fun f hf hp => by
  rw [add_div]
  exact (h f hf hp).box (h' f hf hp)
theorem imp2 (h : N.Pred55 p D c y) (h' : Eq7 y y' (c' / (p : ℝ) ^ D)) : N.Pred55 p D (c + 2 * c') y' := fun f hf hp =>
  (((h f hf hp).struct_add2 h'.symm).struct_add h').mono (le_of_eq (by ring))
theorem twistBy (h : N.Pred55 p D c y) {u : (LabelledNetwork M)ˣ} (hu : N.CommuteAuxDef u.1) : N.Pred55 p D c (eqMapEndOne u • y) :=
  fun f hf hp => (h f hf hp).conj (hu f)
theorem map_pred_unitTheorem_iff {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) : (N.map h).Pred55 p D c (unitTheoremHom h y) ↔ N.Pred55 p D c y := by
  simp only [Struct66.Pred55, ← theoremHom_aux_eq_map, struct_theoremHom_unitTheorem_iff]
theorem aux340 (hy : N'.Pred64 y) (h₁ : N'.Pred64 N.up) (h₂ : N'.Pred64 N.field98) (h : N.Pred55 p D c (y ⊞₂ N'.up)) :
    N.Pred55 p D c y :=
  fun f hf hp => (h f hf hp).aux340 N'.opposite2 hy hy (commuteAux_iff_stab_step.1 (commuteAux_aux h₁ h₂ f)).2
end Struct66.Pred55

section Cell
variable {C : MeasureFinIsFiniteMeasure X (M.Sub Unit)} {h₁ h₂ : X → ℝ} (H₁ : MeasurableMemMemLp C h₁) (H₂ : MeasurableMemMemLp C h₂) {p D : ℕ} {c c' : ℝ} {y : M.F}
include H₁ H₂ in
theorem MeasurableMemMemLp.add : MeasurableMemMemLp C (h₁ + h₂) := ⟨H₁.field91.add H₂.field91, H₁.mem.add H₂.mem⟩
include H₁ in
theorem MeasurableMemMemLp.mul (a : ℝ) : MeasurableMemMemLp C fun x => a * h₁ x := ⟨H₁.field91.const_mul a, H₁.mem.const_mul a⟩
theorem struct_variableImp_eq_gt (F₁ : (toLpSubToLp H₁).Pred55 p D c y) (F₂ : (toLpSubToLp H₂).Pred55 p D c' y) {φ : ℝ × ℝ → K} (hφ : MeasurableSetInvRange φ)
    (p₁ : ∀ b, Pred38 p D fun a => φ (a, b)) (p₂ : ∀ a, Pred38 p D fun b => φ (a, b)) :
    Struct55 (variableImpTheorem C fun x => φ (h₁ x, h₂ x)) y y ((c + c') / (p : ℝ) ^ D) := by
  let S : Set (X → K) := {u | ∃ f g : ℝ → K, (MeasurableSetInvRange f ∧ Pred38 p D f) ∧ (MeasurableSetInvRange g ∧ Pred38 p D g) ∧ u = f ∘ h₁ * g ∘ h₂}
  have one : MeasurableSetInvRange (1 : ℝ → K) ∧ Pred38 p D (1 : ℝ → K) := ⟨.const 1, fun _ => rfl⟩
  have mul : ∀ {f g : ℝ → K}, MeasurableSetInvRange f ∧ Pred38 p D f → MeasurableSetInvRange g ∧ Pred38 p D g → MeasurableSetInvRange (f * g) ∧ Pred38 p D (f * g) :=
    fun hf hg => ⟨hf.1.map₂ hg.1 (· * ·), fun a => congrArg₂ (· * ·) (hf.2 a) (hg.2 a)⟩
  have ind : ∀ T : Set ℝ, MeasurableSet T →
      MeasurableSetInvRange (T.indicator (1 : ℝ → K) ∘ truncMod p D) ∧ Pred38 p D (T.indicator (1 : ℝ → K) ∘ truncMod p D) :=
    fun T hT => ⟨(MeasurableSetInvRange.indicator2 hT).comp (measurable_truncMod p D),
      fun a => congrArg (T.indicator 1) (periodic_truncMod_one_div p D a)⟩
  have e : (fun x => φ (h₁ x, h₂ x)) = φ ∘ fun x => (truncMod p D (h₁ x), truncMod p D (h₂ x)) :=
    funext fun x => (((p₁ _).truncMod_eq3 _).trans ((p₂ _).truncMod_eq3 _)).symm
  rw [e]
  refine struct_variableImp_comp (S := S) ⟨1, 1, one, one, (mul_one _).symm⟩ ?_ ?_ ?_ ?_ hφ
  · rintro _ ⟨f, g, hf, hg, rfl⟩ _ ⟨f', g', hf', hg', rfl⟩
    exact ⟨f * f', g * g', mul hf hf', mul hg hg', mul_mul_mul_comm _ _ _ _⟩
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    exact (hf.1.comp H₁.field91).map₂ (hg.1.comp H₂.field91) (· * ·)
  · rintro _ ⟨f, g, hf, hg, rfl⟩
    rw [variableImp_mul_eq_variableImp (hf.1.comp H₁.field91) (hg.1.comp H₂.field91), ← toLp_aux_eq_variableImp H₁ hf.1, ← toLp_aux_eq_variableImp H₂ hg.1, add_div]
    exact (F₁ f hf.1 hf.2).mul (F₂ g hg.1 hg.2)
  · refine Measurable.prodMk (m := .generateFrom (absIndicatorOne S)) (measurable_generateFrom_absIndicator fun T hT => ?_)
      (measurable_generateFrom_absIndicator fun T hT => ?_)
    · exact ⟨_, 1, ind T hT, one, (mul_one _).symm⟩
    · exact ⟨1, _, one, ind T hT, (one_mul _).symm⟩
theorem toLp_add_pred_add (F₁ : (toLpSubToLp H₁).Pred55 p D c y) (F₂ : (toLpSubToLp H₂).Pred55 p D c' y) : (toLpSubToLp (H₁.add H₂)).Pred55 p D (c + c') y := by
  intro f hf hp
  rw [toLp_aux_eq_variableImp _ hf]
  have hφ : MeasurableSetInvRange fun q : ℝ × ℝ => f (q.1 + q.2) := hf.comp (measurable_fst.add measurable_snd)
  have p₁ : ∀ b, Pred38 p D fun a => f (a + b) := fun b a => by
    simp only
    rw [add_right_comm, hp]
  have p₂ : ∀ a, Pred38 p D fun b => f (a + b) := fun a b => by
    simp only
    rw [← add_assoc, hp]
  have h := struct_variableImp_eq_gt H₁ H₂ F₁ F₂ hφ p₁ p₂
  exact h
theorem eqMap_toLp_add_tor (hp : p ≠ 0) (F₁ : (toLpSubToLp H₁).Pred55 p D c y) (F₂ : (toLpSubToLp H₂).Pred55 p D c' y) (t : Kˣ) :
    Eq7 (eqMapEndOne ((toLpSubToLp (H₁.add H₂)).tor p D t) • y) (eqMapEndOne ((toLpSubToLp H₁).tor p D t * (toLpSubToLp H₂).tor p D t) • y)
      ((c + c') / (p : ℝ) ^ D) := by
  have hq : (p : ℝ) ^ D ≠ 0 := pow_ne_zero D (by exact_mod_cast hp)
  let ψ : ℝ × ℝ → Kˣ := fun q => t ^ (mulPowTheorem p D (q.1 + q.2) - mulPowTheorem p D q.1 - mulPowTheorem p D q.2)
  have hψ : MeasurableSetInvRange ψ := (MeasurableSetInvRange.measurableSet3 ((((measurable_mulPow p D).comp measurable_add).sub
    ((measurable_mulPow p D).comp measurable_fst)).sub ((measurable_mulPow p D).comp measurable_snd))).map (t ^ ·)
  have p₁ : ∀ b, Pred38 p D fun a => ψ (a, b) := fun b a => by
    simp only [ψ]
    rw [add_right_comm, mulPow_add_one_div hq, mulPow_add_one_div hq, add_sub_add_right_eq_sub]
  have p₂ : ∀ a, Pred38 p D fun b => ψ (a, b) := fun a b => by
    simp only [ψ]
    rw [← add_assoc, mulPow_add_one_div hq, mulPow_add_one_div hq, sub_right_comm, add_sub_add_right_eq_sub, sub_right_comm]
  have sh := fun g : Kˣ → K => struct_variableImp_eq_gt H₁ H₂ F₁ F₂ (hψ.map g) (fun b a => congrArg g (p₁ b a))
    fun a b => congrArg g (p₂ a b)
  have hψ' : MeasurableSetInvRange fun x => ψ (h₁ x, h₂ x) := hψ.comp (H₁.field91.prodMk H₂.field91)
  have tor : MeasurableSetInvRange fun a => (t : K) ^ mulPowTheorem p D a := (measurableSet_mulPow2 p D).map ((t : K) ^ ·)
  set T := (toLpSubToLp H₁).tor p D t * (toLpSubToLp H₂).tor p D t with hT
  obtain ⟨u, hu⟩ : ∃ u, (toLpSubToLp (H₁.add H₂)).tor p D t = T * u := ⟨_, (mul_inv_cancel_left T _).symm⟩
  have hu' : u.1 = variableImpTheorem C fun x => ψ (h₁ x, h₂ x) := by
    rw [← T.mul_right_inj, ← Units.val_mul, ← hu, hT, Units.val_mul]
    simp only [Struct66.tor_one_eq_aux_eq_gt_pow]
    rw [toLp_aux_eq_variableImp _ tor, toLp_aux_eq_variableImp _ tor, toLp_aux_eq_variableImp _ tor, ← variableImp_mul_eq_variableImp (tor.comp H₁.field91) (tor.comp H₂.field91),
      ← variableImp_mul_eq_variableImp (by exact (tor.comp H₁.field91).map₂ (tor.comp H₂.field91) (· * ·)) (hψ'.map Units.val)]
    congr 1
    funext x
    simp only [ψ, Pi.mul_apply, Pi.add_apply, Function.comp_apply, Units.val_zpow_eq_zpow_val,
      ← zpow_add₀ t.ne_zero]
    congr 1
    ring
  rw [hu, map_mul, mul_smul]
  refine Eq7.smul _ (eqMap_smul_iff_struct.2 ?_)
  rw [inv_one_eq_variableImp hψ' hu', hu']
  exact ⟨sh Units.val, sh fun s => ((s⁻¹ : Kˣ) : K)⟩
theorem toLp_pred_add_mul (hp : p ≠ 0) (e : ℕ) (F : (toLpSubToLp (H₁.mul ((p : ℝ) ^ e))).Pred55 p D c y) :
    (toLpSubToLp H₁).Pred55 p (D + e) (c * (p : ℝ) ^ e) y := by
  intro f hf hper
  have hq : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp)
  have hg : MeasurableSetInvRange (f ∘ fun b => b / (p : ℝ) ^ e) := hf.comp (measurable_id.div_const _)
  have h := F _ hg fun b => by
    rw [Function.comp_apply, add_div, div_div, ← pow_add]
    exact hper _
  have e₁ : (f ∘ fun b => b / (p : ℝ) ^ e) ∘ (fun x => (p : ℝ) ^ e * h₁ x) = f ∘ h₁ :=
    funext fun x => congrArg f (mul_div_cancel_left₀ _ hq)
  rw [toLp_aux_eq_variableImp _ hg, e₁] at h
  rw [toLp_aux_eq_variableImp _ hf, pow_add, mul_div_mul_right _ _ hq]
  exact h
end Cell

theorem pred_one2 (p : ℕ) [Fact p.Prime] [CharP K p] {N : Struct66 M} {y : M.F}
    (h : ∀ j i : ℕ, Struct55 (N.aux43 fun a => mulAddModP K (-1) (-1) i (mulPowTheorem p j a)) y y (i / (p : ℝ) ^ j)) (D : ℕ) :
    N.Pred55 p D 1 y := by
  intro f hf hper
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have simp : ∀ (j : ℕ) (g : ℤ → K), MeasurableSetInvRange (g ∘ mulPowTheorem p j) := fun j g => (measurableSet_mulPow2 p j).map g
  rw [show f = f ∘ truncMod p D from funext fun a => (hper.truncMod_eq3 a).symm]
  refine struct_variableImp_comp (S := absExistsImpPeriodicPow K p D) ⟨0, 1, fun _ => rfl, rfl⟩ (mul_mem_absExists (by omega) D) ?_ ?_
    (measurable_generateFrom_absIndicator_absExists hp D) hf
  · rintro _ ⟨k, g, -, rfl⟩
    exact simp _ g
  rintro _ ⟨k, g, hg, rfl⟩
  let S : Set (ℝ → K) := {u | ∃ i < p ^ k, u = mulAddModP K (-1) (-1) i ∘ mulPowTheorem p (D + k)}
  refine (measurableSet_and_struct_variableImp (S := S) ?_ ?_ ?_).2
  · rintro _ ⟨i, -, rfl⟩
    exact simp _ _
  · rintro _ ⟨i, hi, rfl⟩
    refine (h (D + k) i).mono ?_
    have hi' : (i : ℝ) ≤ (p : ℝ) ^ k := by exact_mod_cast hi.le
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add, mul_comm]
    gcongr
  · obtain ⟨co, h6⟩ := eq_sum_mem_range_of_exists p k hg
    have e : g ∘ mulPowTheorem p (D + k) = ∑ i ∈ Finset.range (p ^ k), co i • mulAddModP K (-1) (-1) i ∘ mulPowTheorem p (D + k) :=
      funext fun a => by simp [h6]
    rw [e]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)

def ExistsAtTopNamespace (N : Struct66 M) (p : ℕ) {ι : Type} (y : ℕ → ι → M.F) : Prop := ∃ c : ℝ, ∀ᶠ D in atTop, ∀ i, N.Pred55 p D c (y D i)
namespace ExistsAtTopNamespace
variable {N N' : Struct66 M} {p : ℕ} {ι ι' : Type} {y y' : ℕ → ι → M.F}
theorem aux313 (h : ∀ D i, N.Pred64 (y D i)) : ExistsAtTopNamespace N p y :=
  ⟨0, .of_forall fun D i => .aux313 (h D i)⟩
theorem sub6 (h : ExistsAtTopNamespace N p y) : ExistsAtTopNamespace N.sub6 p y := h.imp fun _ hc => hc.mono fun _ hD i => (hD i).sub6
theorem box (h : ExistsAtTopNamespace N p y) (h' : ExistsAtTopNamespace N p y') : ExistsAtTopNamespace N p fun D i => y D i ⊞₂ y' D i := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + c', (hc.and hc').mono fun _ hD i => (hD.1 i).box (hD.2 i)⟩
theorem existsAt2 (h : ExistsAtTopNamespace N p y) (h' : ExistsAtTopDiv p y y') : ExistsAtTopNamespace N p y' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  exact ⟨c + 2 * c', (hc.and hc').mono fun _ hD i => (hD.1 i).imp2 (hD.2 i)⟩
theorem twistBy (h : ExistsAtTopNamespace N p y) {u : ℕ → ι → (LabelledNetwork M)ˣ} (hu : ∀ D i, N.CommuteAuxDef (u D i).1) :
    ExistsAtTopNamespace N p fun D i => eqMapEndOne (u D i) • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i => (hD i).twistBy (hu D i)
theorem comp (h : ExistsAtTopNamespace N p y) (f : ℕ → ι' → ι) : ExistsAtTopNamespace N p fun D i => y D (f D i) :=
  h.imp fun _ hc => hc.mono fun D hD i => hD (f D i)
theorem aux207 {J : Type} [Finite J] (f : ι → J) (h : ∀ j, ExistsAtTopNamespace N p fun D (i : {i // f i = j}) => y D i) :
    ExistsAtTopNamespace N p y := by
  choose c hc using h
  obtain ⟨b, hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨b, (eventually_all.2 hc).mono fun D hD i => (hD (f i) ⟨i, rfl⟩).mono (hb ⟨_, rfl⟩)⟩
end ExistsAtTopNamespace

end CoreLib.JetTheory
