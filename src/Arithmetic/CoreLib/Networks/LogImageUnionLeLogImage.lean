module

public import Arithmetic.CoreLib.Networks.CMFieldProperties
import Arithmetic.CoreLib.VarPath.FinsetImpPos
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm
import Arithmetic.CoreLib.Networks.MulLogMulLePowAddMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks
variable {I I' J : Finset BitIdx} {j : ℕ}

def CMFieldProperties.split (h : I ⊆ J) (h' : I' ⊆ J) (ω : CMFieldProperties J j) : CMFieldProperties I j × CMFieldProperties I' j := (ω.eq52 h, ω.eq52 h')

theorem CMFieldProperties.injective_split (h : I ⊆ J) (h' : I' ⊆ J) (tendstoAtTop : J ⊆ I ∪ I') :
    Function.Injective (CMFieldProperties.split h h' : CMFieldProperties J j → _) := by
  intro ω ω' e
  refine Subtype.ext (funext fun i => funext fun n => ?_)
  rcases mem_union.1 (tendstoAtTop n.2) with hn | hn
  · exact congrArg (fun η : CMFieldProperties I j × CMFieldProperties I' j => η.1.1 i ⟨n, hn⟩) e
  · exact congrArg (fun η : CMFieldProperties I j × CMFieldProperties I' j => η.2.1 i ⟨n, hn⟩) e

private theorem CMFieldProperties.eq_iff_extend2_one_extend2_one {Y : VarT BitIdx} {ω ω' : CMFieldProperties I j} :
    ω.fn225 Y = ω'.fn225 Y ↔ ∀ i, Y (extend2 I (ω.1 i)) (extend2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties.fn225, eqEq6, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact forall_congr' fun _ => ⟨fun h => (h _).2 (Y.refl _), fun h _ => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

theorem CMFieldProperties.eq_iff_eq_and (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : VarT BitIdx} (hY : Y.Supported I) (hY' : Y'.Supported I') (ω ω' : CMFieldProperties J j) :
    ω.fn225 (Y ⊓ Y') = ω'.fn225 (Y ⊓ Y') ↔
      (ω.eq52 h).fn225 Y = (ω'.eq52 h).fn225 Y ∧ (ω.eq52 h').fn225 Y' = (ω'.eq52 h').fn225 Y' := by
  rw [← CMFieldProperties.eq_iff_eq h hY, ← CMFieldProperties.eq_iff_eq h' hY']
  simp only [CMFieldProperties.eq_iff_extend2_one_extend2_one]
  exact forall_and

private theorem image_cMFieldProperties_imp_struct (h : I ⊆ J) (h' : I' ⊆ J) {Y Y' : VarT BitIdx} (hY : Y.Supported I) (hY' : Y'.Supported I') :
    #(univ.image (CMFieldProperties.fn225 (Y ⊓ Y') : CMFieldProperties J j → Struct36 J j)) ≤
      #(univ.image (CMFieldProperties.fn225 Y : CMFieldProperties I j → Struct36 I j)) *
        #(univ.image (CMFieldProperties.fn225 Y' : CMFieldProperties I' j → Struct36 I' j)) := by
  let pair (ω : CMFieldProperties J j) := ((ω.eq52 h).fn225 Y, (ω.eq52 h').fn225 Y')
  have hfac : Function.FactorsThrough (CMFieldProperties.fn225 (Y ⊓ Y')) pair := fun ω ω' e =>
    (CMFieldProperties.eq_iff_eq_and h h' hY hY' ω ω').2 (Prod.ext_iff.1 e)
  rw [← card_product]
  refine card_le_card_of_surjOn (Function.extend pair (CMFieldProperties.fn225 (Y ⊓ Y')) fun _ _ => ∅) fun z hz => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hz
  exact ⟨pair ω, mem_coe.2 (mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩),
    hfac.extend_apply _ ω⟩

private theorem zero_lt_image_cMFieldProperties (hj : #I ≤ j) (Y : VarT BitIdx) :
    (0 : ℝ) < #(univ.image (CMFieldProperties.fn225 Y : CMFieldProperties I j → Struct36 I j)) :=
  have := CMFieldProperties.nonempty6 hj
  Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))

theorem logImage_union_le_logImage (I I' : Finset BitIdx) (hd : Disjoint I I') : ∃ C : ℝ, ∀ (j : ℕ), #(I ∪ I') ≤ j →
    ∀ Y Y' : VarT BitIdx, Y.Supported I → Y'.Supported I' →
      logImageCMFieldProperties (Y ⊓ Y') (I ∪ I') j ≤ logImageCMFieldProperties Y I j + logImageCMFieldProperties Y' I' j ∧
      logImageCMFieldProperties Y I j + logImageCMFieldProperties Y' I' j ≤ logImageCMFieldProperties (Y ⊓ Y') (I ∪ I') j + C * (j + 1) := by
  obtain ⟨C, hC⟩ := of_exists_varT I
  obtain ⟨C', hC'⟩ := of_exists_varT I'
  obtain ⟨C'', hC''⟩ := of_exists_varT (I ∪ I')
  refine ⟨C + C' + C'', fun j hj Y Y' hY hY' => ⟨?_, ?_⟩⟩
  · have hI := (card_le_card (subset_union_left (s₂ := I'))).trans hj
    have hI' := (card_le_card (subset_union_right (s₁ := I))).trans hj
    rw [logImageCMFieldProperties, logImageCMFieldProperties, logImageCMFieldProperties, ← Real.log_mul (zero_lt_image_cMFieldProperties hI Y).ne' (zero_lt_image_cMFieldProperties hI' Y').ne', ← Nat.cast_mul]
    exact Real.log_le_log (zero_lt_image_cMFieldProperties hj _)
      (Nat.cast_le.2 (image_cMFieldProperties_imp_struct subset_union_left subset_union_right hY hY'))
  · have h₁ := (abs_le.1 (hC Y j ((card_le_card subset_union_left).trans hj))).2
    have h₂ := (abs_le.1 (hC' Y' j ((card_le_card subset_union_right).trans hj))).2
    have h₃ := (abs_le.1 (hC'' (Y ⊓ Y') j hj)).1
    rw [entropy_union_eq_entropy_add_entropy hd hY hY'] at h₃
    linarith

private theorem logImage_ofCoords_eq : logImageCMFieldProperties (ofCoords I) I j = fn83 I j := by
  have hinj : Function.Injective (CMFieldProperties.fn225 (ofCoords I) : CMFieldProperties I j → Struct36 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => by
      simpa [extend2] using NeZeroImp.ofCoords_iff_mem_eq.1 (CMFieldProperties.eq_iff_extend2_one_extend2_one.1 e i) n n.2
  rw [logImageCMFieldProperties, card_image_of_injective _ hinj, card_univ, fn83]

private theorem logImage_le (hj : #I ≤ j) (Y : VarT BitIdx) : logImageCMFieldProperties Y I j ≤ fn83 I j :=
  Real.log_le_log (zero_lt_image_cMFieldProperties hj Y) (Nat.cast_le.2 card_image_le)

private theorem zero_lt_card_cMFieldProperties (hj : #I ≤ j) : (0 : ℝ) < Fintype.card (CMFieldProperties I j) :=
  Nat.cast_pos.2 (Fintype.card_pos_iff.2 (CMFieldProperties.nonempty6 hj))

private theorem le193 : Fintype.card (CMFieldProperties I j) ≤ Fintype.card (ImpFinSize I) ^ 2 ^ j := by
  have := Fintype.card_le_of_injective (fun ω : CMFieldProperties I j => ω.1) Subtype.val_injective
  rwa [Fintype.card_fun, Fintype.card_fin] at this

private theorem card_cMFieldProperties_mul_card (hd : Disjoint I I') : ∃ c : ℕ, ∀ j : ℕ, #(I ∪ I') + 1 ≤ j →
    (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j) : ℝ) ≤ (2 ^ j) ^ c * Fintype.card (CMFieldProperties (I ∪ I') j) := by
  obtain ⟨C, hC⟩ := logImage_union_le_logImage I I' hd
  refine ⟨⌈4 * |C|⌉₊, fun j hj => ?_⟩
  have tendstoAtTop : #(I ∪ I') ≤ j := by omega
  have hI := zero_lt_card_cMFieldProperties ((card_le_card subset_union_left).trans tendstoAtTop)
  have hI' := zero_lt_card_cMFieldProperties ((card_le_card subset_union_right).trans tendstoAtTop)
  have h := (hC j tendstoAtTop (ofCoords I) (ofCoords I') le_rfl le_rfl).2
  rw [logImage_ofCoords_eq, logImage_ofCoords_eq] at h
  have hconst : C * (j + 1) ≤ ⌈4 * |C|⌉₊ * (j * Real.log 2) := by
    have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.2 (by omega)
    have h6 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    calc C * (j + 1) ≤ |C| * (j + j) := by gcongr; exact le_abs_self C
      _ = 4 * |C| * (j * (1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  rw [← Real.log_le_log_iff (mul_pos hI hI') (mul_pos (by positivity) (zero_lt_card_cMFieldProperties tendstoAtTop)),
    Real.log_mul hI.ne' hI'.ne', Real.log_mul (by positivity) (zero_lt_card_cMFieldProperties tendstoAtTop).ne', Real.log_pow, Real.log_pow]
  exact h.trans ((add_le_add (logImage_le tendstoAtTop _) hconst).trans_eq (add_comm _ _))

open Classical in
theorem zero_lt_and_le_of_exists_add (h : I ⊆ J) (h' : I' ⊆ J) (hd : Disjoint I I') (tendstoAtTop : J ⊆ I ∪ I') :
    ∃ C : ℕ, ∀ j : ℕ, #J + 1 ≤ j → ∃ (m lo hi : ℕ) (g : Fin m → Equiv.Perm (Fin (2 ^ j)) × Equiv.Perm (Fin (2 ^ j))),
      0 < lo ∧ m ≤ (2 ^ j) ^ C ∧
      (1 - 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties J j) ≤
        lo * (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)) ∧
      (hi : ℝ) * (Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j)) ≤
        (1 + 1 / 2 ^ j : ℝ) * m * Fintype.card (CMFieldProperties J j) ∧
      ∀ (a : CMFieldProperties I j) (a' : CMFieldProperties I' j),
        #{c | ∃ ω : CMFieldProperties J j, ((g c).1 • ω.eq52 h, (g c).2 • ω.eq52 h') = (a, a')} ∈ Set.Icc lo hi := by
  obtain rfl : J = I ∪ I' := tendstoAtTop.antisymm (union_subset h h')
  obtain ⟨c, hc⟩ := card_cMFieldProperties_mul_card hd
  let D := Fintype.card (ImpFinSize I) * Fintype.card (ImpFinSize I')
  refine ⟨c + D + 5, fun j hj => ?_⟩
  have h6 : #(I ∪ I') ≤ j := by omega
  have hk : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
  set N : ℝ := Fintype.card (CMFieldProperties I j) * Fintype.card (CMFieldProperties I' j) with hN
  have h8 : 0 < N :=
    mul_pos (zero_lt_card_cMFieldProperties ((card_le_card h).trans h6)) (zero_lt_card_cMFieldProperties ((card_le_card h').trans h6))
  have h9 : N ≤ (D : ℝ) ^ 2 ^ j := by
    rw [hN, Nat.cast_mul, mul_pow]
    exact_mod_cast Nat.mul_le_mul le193 le193
  let p : ℝ := Fintype.card (CMFieldProperties (I ∪ I') j) / N
  have hp0 : 0 < p := div_pos (zero_lt_card_cMFieldProperties h6) h8
  have h10 : p * N = Fintype.card (CMFieldProperties (I ∪ I') j) := div_mul_cancel₀ _ h8.ne'
  have h11 : 1 ≤ ((2 ^ j : ℕ) : ℝ) ^ c * p := by
    rw [← mul_div_assoc, one_le_div h8, Nat.cast_pow, Nat.cast_two]
    exact hc j hj
  have hε : (0 : ℝ) < 1 / 2 ^ j := by positivity
  have hε' : (1 / 2 ^ j : ℝ) < 1 := (div_lt_one (by positivity)).2 (one_lt_pow₀ one_lt_two (by omega))
  have hm := NSAbsExistsMem.mul_log_mul_le_pow_add_mul hk h8 h9 h11
  set m := (2 ^ j) ^ (c + D + 5)
  have hm0 : (0 : ℝ) < m := by positivity
  rw [Nat.cast_pow 2 j, Nat.cast_two] at hm
  obtain ⟨g, hg⟩ := NSAbsExistsMem.abs_exists_mem_one (Equiv.Perm (Fin (2 ^ j)))
    (S := univ.map ⟨CMFieldProperties.split h h', CMFieldProperties.injective_split h h' tendstoAtTop⟩) (p := p) (by rw [card_map, card_univ, h10])
    hε hε'.le hm
  refine ⟨m, ⌈(1 - 1 / 2 ^ j) * (m * p)⌉₊, ⌊(1 + 1 / 2 ^ j) * (m * p)⌋₊, g,
    Nat.ceil_pos.2 (mul_pos (sub_pos.2 hε') (mul_pos hm0 hp0)), le_rfl, ?_, ?_, fun a a' => ?_⟩
  · rw [← h10, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) h8.le
  · rw [← h10, ← mul_assoc _ p, mul_assoc _ (m : ℝ) p]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) h8.le
  · convert hg (a, a') using 4
    simp [CMFieldProperties.split]

end CoreLib.Networks
