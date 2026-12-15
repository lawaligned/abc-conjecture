module

public import Arithmetic.CoreLib.JetTheory.WittVectorImpLabelledNetwork
import Arithmetic.CoreLib.JetTheory.ZeroCoeffZero

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace CoreLib.JetTheory
open MetricCone CoreLib.ModP
variable {K : Type} [Field K] {M M' : FinSystem.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → Struct66 M) (D : ℕ)

def mulSub (w : ZMod (p ^ n)) : (LabelledNetwork M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def eqZeroOneZeroTor (w : ZMod (p ^ n)) (τ : K) : (LabelledNetwork M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * mulSub L D w * (L 0).tor p D (Units.mk0 τ h)
def ofFnFinEq (ξ : WittVector p K) : (LabelledNetwork M)ˣ :=
  (List.ofFn fun j : Fin n => eqZeroOneZeroTor L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem eqZero_zero_eq_one (w : ZMod (p ^ n)) : eqZeroOneZeroTor L D w 0 = 1 := dite_eq_left rfl

theorem map_theoremHom_toMonoidHom_eqZero {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (theoremHomTov747052 Φ).toMonoidHom (eqZeroOneZeroTor L D w τ) = eqZeroOneZeroTor (fun z => (L z).map h) D w τ := by
  unfold eqZeroOneZeroTor mulSub
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, Struct66.map_theoremHom_toMonoidHom_tor _ h]

private def carrierEqAbsImpCommute : Subalgebra K (LabelledNetwork M) where
  carrier := {x | (∀ φ, (∀ z, (L z).CommuteAuxDef φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).Pred37 T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.one_one T).smul a⟩

private theorem aux_mem_carrierEq (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).aux43 f ∈ carrierEqAbsImpCommute L :=
  ⟨fun _ h => (h z f).symm, fun _ h => Struct66.stab_aux2 (h z) f⟩

private theorem mem_carrierEq2 {G : ImpIdemMulEqNe M} (hπ : ∀ a, G.π a ∈ carrierEqAbsImpCommute L) (x : LabelledNetwork M)
    (h : ∀ a b, G.π a * x * G.π b ∈ carrierEqAbsImpCommute L) : x ∈ carrierEqAbsImpCommute L := by
  refine ⟨fun φ hφ => NSAntiAntitoneMap.eq336 G fun a b => ?_, fun T hT => G.stab fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem eq_zero_prOf_and (hL : ∀ z, (L z).field98 = (L 0).field98) : ∃ G : ImpIdemMulEqNe M, (∀ i, G.π i = (L 0).prOf p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, NSZeroCoeffZero.ZeroCoeffZero G (carrierEqAbsImpCommute L) (fun τ => (eqZeroOneZeroTor L D w (τ j)).1) c) ∧
      ∃ c, NSZeroCoeffZero.ZeroCoeffZero G (carrierEqAbsImpCommute L) (fun τ => (eqZeroOneZeroTor L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).aux496 hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, h6, -, h8⟩ := (L (w * 2⁻¹)).aux496 hp D
  have statement_eq : ∀ i, G'.ltLt i = G.ltLt i := fun i => by rw [lt, h8, hL]
  have hπ : ∀ a, G.π a ∈ carrierEqAbsImpCommute L := fun a => π a ▸ aux_mem_carrierEq L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.aux43 fun i => (t : K) ^ i := fun t => (fn _).symm
  have sumMemRangePowTensor : ∀ (u : (LabelledNetwork M)ˣ) (f : K → (LabelledNetwork M)ˣ), u.1 ∈ carrierEqAbsImpCommute L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, NSZeroCoeffZero.ZeroCoeffZero G (carrierEqAbsImpCommute L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine NSZeroCoeffZero.zeroCoeff_imp_eq_gt (f := fun t => (f t).1) (mem_carrierEq2 L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact NSZeroCoeffZero.mul_one_mul_eq up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact NSZeroCoeffZero.mul_aux_eq_gt up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have h9 : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have h10 : ((L 0).tor p D (-1)).1 = G.aux43 s := by simp only [tor, s]
  have h11 : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.aux43 s := by
    simp only [Struct66.tor_one_eq_aux_eq_gt_pow, h6, s]
  have val : (mulSub L D w).1 = G'.aux43 s * G.aux43 s := by rw [mulSub, Units.val_mul, h10, h11]
  have val' : (mulSub L D w)⁻¹.1 = G.aux43 s * G'.aux43 s := by
    rw [mulSub, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, h10, h11]
  have mem₀ : G.aux43 s ∈ carrierEqAbsImpCommute L := fn s ▸ aux_mem_carrierEq L 0 _
  have mem₁ : G'.aux43 s ∈ carrierEqAbsImpCommute L := h6 s ▸ aux_mem_carrierEq L _ _
  have block : ∀ a b, G.π a * (mulSub L D w).1 * G.π b = s b • (G.π a * G'.aux43 s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.aux43 s), G.aux_mul_eq_smul, mul_smul_comm]
  have h14 : ∀ a b, G.π a * (mulSub L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.aux43 s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.mul_aux_eq_smul, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine sumMemRangePowTensor (mulSub L D w) (eqZeroOneZeroTor L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (eqZero_zero_eq_one L D w)
      fun t ht => dite_eq_right ht
    · rw [block, NSZeroCoeffZero.mul_aux_mul_eq_zero statement_eq s h, _root_.smul_zero]
    · rw [block, NSZeroCoeffZero.mul_aux_mul_eq_smul statement_eq, smul_smul, h9, one_smul]
  · refine sumMemRangePowTensor (mulSub L D w)⁻¹ (fun t => (eqZeroOneZeroTor L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [eqZero_zero_eq_one, inv_one]) fun t ht => ?_
    · rw [h14, NSZeroCoeffZero.mul_aux_mul_eq_zero statement_eq s h, _root_.smul_zero]
    · rw [h14, NSZeroCoeffZero.mul_aux_mul_eq_smul statement_eq, smul_smul, h9, one_smul]
    · rw [eqZeroOneZeroTor, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem pred_eq_gt_coeff {N : Struct66 M} {G : ImpIdemMulEqNe M} (π : ∀ i, G.π i = N.prOf p D i) {A : Subalgebra K (LabelledNetwork M)}
    {F : (Fin n → K) → LabelledNetwork M} {c : MvPowerSeries (Fin n) (LabelledNetwork M)} (h : NSZeroCoeffZero.ZeroCoeffZero G A F c)
    {f : WittVector p K → LabelledNetwork M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    Pred3 N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, NSZeroCoeffZero.hom, Finset.sum_mul, smul_mul_assoc, prodFinCoeff] using h.poly _ a k

theorem ofFn_zero_eq_one : ofFnFinEq L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), eqZero_zero_eq_one]
set_option linter.unusedSectionVars false in
theorem ofFn_eq_ofFn_field {ξ field47 : WittVector p K} (h : ∀ j < n, ξ.coeff j = field47.coeff j) : ofFnFinEq L D ξ = ofFnFinEq L D field47 :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem map_theoremHom_toMonoidHom_ofFn {Φ : M.toLatticeSystem.Hom M'.toLatticeSystem} (h : FinSystem.FintypeSubDimOf Φ) (ξ : WittVector p K) :
    Units.map (theoremHomTov747052 Φ).toMonoidHom (ofFnFinEq L D ξ) = ofFnFinEq (fun z => (L z).map h) D ξ := by
  rw [ofFnFinEq, ofFnFinEq, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => map_theoremHom_toMonoidHom_eqZero L D h _ _)
theorem aux502 (hL : ∀ z, (L z).field98 = (L 0).field98) : ∃ co imp9 : (Fin n →₀ ℕ) → LabelledNetwork M,
    Pred3 (L 0) D (fun ξ => (ofFnFinEq L D ξ).1) co ∧ Pred3 (L 0) D (fun ξ => (ofFnFinEq L D ξ)⁻¹.1) imp9 ∧
    (∀ φ, (∀ z, (L z).CommuteAuxDef φ) → (∀ ξ, Commute φ (ofFnFinEq L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (imp9 I)) ∧
    ∀ T, (∀ z, (L z).Pred37 T) →
      (∀ ξ, Stab (ofFnFinEq L D ξ).1 T ∧ Stab (ofFnFinEq L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (imp9 I) T := by
  obtain ⟨G, π, sumMemRangePowTensor⟩ := eq_zero_prOf_and L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (eqZeroOneZeroTor L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (eqZeroOneZeroTor L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := NSZeroCoeffZero.zeroCoeff_prod (G := G) (A := carrierEqAbsImpCommute L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (sumMemRangePowTensor _ j).1
  obtain ⟨c', hc'⟩ := NSZeroCoeffZero.zeroCoeff_prod (G := G) (A := carrierEqAbsImpCommute L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (sumMemRangePowTensor _ j).2
  have val : ∀ ξ, (ofFnFinEq L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [ofFnFinEq, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (ofFnFinEq L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [ofFnFinEq, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, pred_eq_gt_coeff D π hc val, pred_eq_gt_coeff D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end CoreLib.JetTheory
