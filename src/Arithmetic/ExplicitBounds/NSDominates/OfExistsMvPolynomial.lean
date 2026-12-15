import Arithmetic.ExplicitBounds.NSDominates.FactPrimeLt

noncomputable section

namespace ExplicitBounds2.NSDominates

open CoreLib CoreLib.JetTheory.Jet

variable {γ Φ B : Type} {s : ℕ}

namespace NSAbsInlNone

def renameMapToRingHomDef : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def inrDefRenameMap (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def renameMapPowMul (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  renameMapToRingHomDef dl ^ a * (inrDefRenameMap false * inrDefRenameMap true) ^ (b + 1)

def renameMapPowMul2 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (renameMapToRingHomDef dl ^ (a - k) * inrDefRenameMap (!j) ^ (b + 1) * inrDefRenameMap j ^ ((b : ℤ) + 1 + z).toNat) * P

def mapRenameMapDef (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map renameMapToRingHomDef

def absInlNone (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (a b : ℕ) (κ : Fin3 Φ B s) :
    TowerConstants2 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => renameMapPowMul2 𝓜.dl a b 1 κ.side 0 (mapRenameMapDef 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => renameMapPowMul2 𝓜.dl a b 2 κ.side 0 (mapRenameMapDef 𝓜 g * mapRenameMapDef 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => renameMapPowMul2 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => renameMapPowMul2 𝓜.dl a b 1 κ.side (-κ.e i) (mapRenameMapDef 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    renameMapPowMul2 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (mapRenameMapDef 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def addSideSub (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (l D a b : ℕ) (κ : Fin3 Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  renameMapPowMul2 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (mapRenameMapDef 𝓜 (𝓜.field27 κ.frame) ^ l * mapRenameMapDef 𝓜 κ.top ^ D)

def sumNatAbsAdd {φ : Type} [Fintype φ] (κ : φ → Fin3 Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def eqEq15 (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → Fin3 Φ B s)
    (l D : ℕ) : MvPolynomialPolynomialMvPolynomial γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ where
  D := renameMapPowMul 𝓜.dl (l + D + 2) (sumNatAbsAdd κ)
  W := 𝓜.W.map renameMapToRingHomDef
  z f := absInlNone 𝓜 (l + D + 2) (sumNatAbsAdd κ) (κ f)
  β f := addSideSub 𝓜 l D (l + D + 2) (sumNatAbsAdd κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem sum_natAbs_add_le {φ : Type} [Fintype φ] (κ : φ → Fin3 Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ sumNatAbsAdd κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem natAbs_le_sumNat {φ : Type} [Fintype φ] (κ : φ → Fin3 Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ sumNatAbsAdd κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (sum_natAbs_add_le κ f)

theorem le_sumNat {φ : Type} [Fintype φ] (κ : φ → Fin3 Φ B s) (f : φ) :
    (κ f).N ≤ sumNatAbsAdd κ :=
  (Nat.le_add_left _ _).trans (sum_natAbs_add_le κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem field_renameMap_eq_field_comp_inl (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    field3 c x (renameMapToRingHomDef q) = field3 c (x ∘ Sum.inl) q := by
  simp [field3, renameMapToRingHomDef, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem field_inrDef_eq_inr (j : Bool) : field3 c x (inrDefRenameMap j) = x (.inr j) := by
  simp [field3, inrDefRenameMap]

theorem field_renameMap_eq_field_comp_inl_pow (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    field3 c x (renameMapPowMul dl a b) =
      field3 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [renameMapPowMul, field_renameMap_eq_field_comp_inl, field_inrDef_eq_inr]

private theorem field_mul_eq_field_mul_field (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    field8 c x Θ (P * P') = field8 c x Θ P * field8 c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem field_pow_eq_field_pow (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    field8 c x Θ (P ^ n) = field8 c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem field_map_renameMap_eq (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    field8 c x Θ (P.map renameMapToRingHomDef) = field8 c (x ∘ Sum.inl) Θ P := by
  rw [field8, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (field_renameMap_eq_field_comp_inl c x))

variable {c x Θ}

private theorem field_renameMap_eq_field (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : field8 c x Θ P = field3 c (x ∘ Sum.inl) dl ^ k * w) :
    field8 c x Θ (renameMapPowMul2 dl a b k j z P) =
      field3 c x (renameMapPowMul dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [renameMapPowMul2, field_mul_eq_field_mul_field, hP, field8, Polynomial.eval₂_C, field_renameMap_eq_field_comp_inl_pow]
  simp only [map_mul, map_pow, field_renameMap_eq_field_comp_inl, field_inrDef_eq_inr, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) {v : Φ → S}
  (fn94 : ∀ f, field3 c (x ∘ Sum.inl) 𝓜.dl * v f =
    field8 c (x ∘ Sum.inl) Θ (𝓜.el f))
include fn94

private theorem field_mapRename_eq_field (g : Φ) :
    field8 c x Θ (mapRenameMapDef 𝓜 g) = field3 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [mapRenameMapDef, field_map_renameMap_eq, fn94]

theorem field_absInl_eq_field (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : Fin3 Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : TowerConstants2 Φ s) :
    field8 c x Θ (absInlNone 𝓜 a b κ i) =
      field3 c x (renameMapPowMul 𝓜.dl a b) * κ.tower2 𝓜 v u i := by
  have hl := field_mapRename_eq_field 𝓜 fn94
  rcases i with (_ | g) | (_ | i) | i
  · exact (field_renameMap_eq_field u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [Fin3.tower2])
  · exact (field_renameMap_eq_field u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [field_mul_eq_field_mul_field, hl, hl]; ring)).trans
      (by simp [Fin3.tower2])
  · exact (field_renameMap_eq_field u hx _ _ _ 1 (by omega) (by omega)
      (by simp [field8])).trans (by simp [Fin3.tower2])
  · exact field_renameMap_eq_field u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact field_renameMap_eq_field u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem field_addSide_eq_field (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : Fin3 Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    field8 c x Θ (addSideSub 𝓜 l D a b κ) =
      field3 c x (renameMapPowMul 𝓜.dl a b) * κ.mul2 𝓜 l D v u := by
  refine (field_renameMap_eq_field u hx _ _ _ (v (𝓜.field27 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [Fin3.mul2, zpow_neg, inv_pow])
  rw [field_mul_eq_field_mul_field, field_pow_eq_field_pow, field_pow_eq_field_pow,
    field_mapRename_eq_field 𝓜 fn94, field_mapRename_eq_field 𝓜 fn94]
  ring

end Eval

end NSAbsInlNone

open NSAbsInlNone in
theorem of_exists_mvPolynomial (γ Φ B : Type) (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → Fin3 Φ B s) (l D : ℕ) :
    ∃ 𝒜 : MvPolynomialPolynomialMvPolynomial γ (Fin s ⊕ Bool) (TowerConstants2 Φ s) φ,
      (∀ I, CommRingImpFin 𝓜 I → 𝒜.FieldImpMemAeval I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ModP.Fbar p)) (f : φ) Q R,
        (κ f).Covec 𝓜 l D p n c Q R → 𝒜.FieldIsAlgClosedAlgebra p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        field3 c t 𝓜.dl ≠ 0 → field8 c t ϑ 𝓜.W = 0 →
        (∀ f, field3 c t 𝓜.dl * v f = field8 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        field3 c x 𝒜.D ≠ 0 ∧ field8 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, field8 c x ϑ (𝒜.z f i) / field3 c x 𝒜.D =
            (κ f).tower2 𝓜 v u i) ∧
          ∀ f, field8 c x ϑ (𝒜.β f) / field3 c x 𝒜.D =
            (κ f).mul2 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨eqEq15 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : field3 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change field3 c x (renameMapPowMul _ _ _) = 0
      rw [field_renameMap_eq_field_comp_inl_pow, h, zero_pow (by omega), zero_mul]
    have hW' : field8 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← field_map_renameMap_eq]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (field3 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        field8 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change field8 c x Θ (Polynomial.derivative (𝓜.W.map renameMapToRingHomDef)) ≠ 0
    rw [Polynomial.derivative_map, field_map_renameMap_eq]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW eqGt5 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ModP.Fbar p) S).injective p
    have h6 : IsUnit (field3 c' x (eqEq15 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h8 : IsUnit (field3 c' x (renameMapPowMul _ _ _)) := h6
    rw [field_renameMap_eq_field_comp_inl_pow, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h8
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h8
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * field8 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have fn94 : ∀ f, field3 c' (x ∘ Sum.inl) 𝓜.dl * v f =
        field8 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).tower2 𝓜 v u := funext fun i => h6.mul_left_cancel <| (eqGt5 i).trans <|
      field_absInl_eq_field 𝓜 fn94 u hx (κ f) (by omega) (natAbs_le_sumNat κ f) i
    have hβ' : β = (κ f).mul2 𝓜 l D v u := h6.mul_left_cancel <| hβ.trans <|
      field_addSide_eq_field 𝓜 fn94 u hx (κ f) (by omega) (le_sumNat κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← field_map_renameMap_eq]) fn94
  · intro F _ c t ϑ v u hdl hW fn94 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, field3 c (x ∘ Sum.inl) 𝓜.dl * v f =
        field8 c (x ∘ Sum.inl) ϑ (𝓜.el f) := fn94
    have hD : field3 c x (eqEq15 𝓜 κ l D).D ≠ 0 := by
      change field3 c x (renameMapPowMul _ _ _) ≠ 0
      rw [field_renameMap_eq_field_comp_inl_pow, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change field8 c x ϑ (𝓜.W.map renameMapToRingHomDef) = 0
      rw [field_map_renameMap_eq]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact field_absInl_eq_field 𝓜 hv' u hx (κ f) (by omega) (natAbs_le_sumNat κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact field_addSide_eq_field 𝓜 hv' u hx (κ f) (by omega) (le_sumNat κ f)

end ExplicitBounds2.NSDominates

end
