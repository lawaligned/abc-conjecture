module

public import Arithmetic.CoreLib.Networks.AbsNoneEqGtBot
public import Arithmetic.CoreLib.Networks.LogImageUnionLeLogImage
public import Arithmetic.CoreLib.Networks.Local2Add

@[expose] public section

open Finset
noncomputable section
namespace CoreLib.Networks.NSFinsetInlFalse
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset BitIdx} {j : ℕ} {L : ℝ}

private theorem smul_eq_smul_iff_eq (Y : VarT BitIdx) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : CMFieldProperties I j) :
    (g • ω).fn225 Y = (g • ω').fn225 Y ↔ ω.fn225 Y = ω'.fn225 Y := by
  rw [CMFieldProperties.smul_eq_gt_inv, CMFieldProperties.smul_eq_gt_inv]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem prodEq_absNone_smul_iff (h : I ⊆ J) (h' : I' ⊆ J) (tendstoAtTop : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → VarPath BitIdx} {x' : VarPath BitIdx} (hx : ∀ i, (x i).Tame I) (hx' : x'.Tame I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : CMFieldProperties J j) :
    prodEqGtTheoremVarPath (absNoneEqGtBot x I E j) x' I' j q (g • a.eq52 h, g' • a.eq52 h') (g • b.eq52 h, g' • b.eq52 h') ↔
      absNoneEqGtBot (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => CMFieldProperties.injective_split h h' tendstoAtTop (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((smul_eq_smul_iff_eq ..).and (smul_eq_smul_iff_eq ..)).trans
      ((CMFieldProperties.eq_iff_eq_and h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_add_log_sub {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have h6 : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have x2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem of_exists_union (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : Zero4 E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : VarPath BitIdx, Local2 (I ∪ I') E x → Local2 (I ∪ I') E x' →
      x.Tame I → x'.Tame I' → logRatioDivMul (x.add x') (I ∪ I') j ≤ logRatioDivMul x I j + logRatioDivMul x' I' j ∧
        logRatioDivMul x I j + logRatioDivMul x' I' j ≤ logRatioDivMul (x.add x') (I ∪ I') j + K * (logRatio j * (j + 1)) := by
  obtain ⟨C, hC⟩ := logImage_union_le_logImage I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.zero_le29 (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : VarPath BitIdx} (hy : Local2 (I ∪ I') E y) := logRatio_eq_logRatio_div hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have x2 (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have x3 (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have x4 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ logRatio j / 2 := by have := zero_le_logRatio j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (logRatio j * (j + 1)) =
      logRatio j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.sum_sub_eq]
    ring
  simp only [hsum (local2_add hx hx'), hsum hx, hsum hx', hK, x4, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (x3 α).1 (x2 α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((x3 α).2.trans ?_) (x2 α)) hw⟩
  gcongr
  exact le_abs_self C

theorem of_exists_struct [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → VarPath BitIdx} {x' : VarPath BitIdx}
    (hx : ∀ i, Local2 (I ∪ I') E (x i)) (hx' : Local2 (I ∪ I') E x') (h : ∀ i, (x i).Tame I) (h' : x'.Tame I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : Struct51 ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → FinsetInlFalse C.φ j L →
      |(C.fn247 (absNoneEqGtBot (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - logRatioDivMul ((x i).add x') (I ∪ I') j) -
        C.fn247 (absNoneEqGtBot x I E j) fun i => β i - logRatioDivMul (x i) I j + L * (fn83 (I ∪ I') j - fn83 I j)| ≤
      L * (2 / 2 ^ j) + K * (logRatio j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := zero_zero hx'.2.2.1
  obtain ⟨K, hK, h6⟩ := of_exists_union hd he
  obtain ⟨c, hc⟩ := zero_lt_and_le_of_exists_add (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.zero_le29 _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (ImpFinSize I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, x2⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have h8 : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have h9 : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := CMFieldProperties.nonempty6 hj'
  have := CMFieldProperties.nonempty6 h8
  have := CMFieldProperties.nonempty6 h9
  have hw := zero_le_logRatio j
  have h10 := x2 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le h10.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (h10.1.trans h10.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset BitIdx) [Nonempty (CMFieldProperties I j)] : (0 : ℝ) < Fintype.card (CMFieldProperties I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨h11, h14⟩ := log_add_log_sub hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← fn83, ← fn83, ← fn83] at h11 h14
  have h15 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h16 : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have h17 : Y * logRatio j * Real.log m ≤ Y * c * (logRatio j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left h16 (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.univ_le_add_last he hL) h15
  have hbase := mul_le_mul_of_nonneg_right (hC.le138 he) h15
  have x3 := mul_le_mul_of_nonneg_left h11 hL.le
  have x4 := mul_le_mul_of_nonneg_left h14 hL.le
  have hτ := fun c => prodEq_absNone_smul_iff subset_union_left subset_union_right subset_rfl he.aux9 h h' (g c).1 (g c).2
  have ht' (a b) (hab : prodEqGtTheoremVarPath (absNoneEqGtBot x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have h18 := C.eq_gt_add_mul_log_le_eq _ hτ ht' hlo (fun p => by convert (x2 p.1 p.2).1)
    fun i => β i - logRatioDivMul ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have h19 := C.eq_gt_add_mul2 _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (x2 p.1 p.2).2)
    fun i => β i - logRatioDivMul ((x i).add x') (I ∪ I') j - C.φ.g (fn156 E) * Real.log m
  obtain ⟨γ, hγ, x5, x6⟩ := C.prodEq_eq_gt_add (absNoneEqGtBot x I E j) hC he hL hx'.1 hx'.2.2 h9
  simp only [sub_add_cancel, hγ, hC.eq401 he hL] at h18 h19
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (logRatio j * (j + 1)) := by positivity
  have h20 : 0 ≤ Y * c * (logRatio j * (j + 1)) := by positivity
  have h22 : 0 ≤ Y ^ 2 * Real.log (Fintype.card (ImpFinSize I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨h19.trans (C.le_add15 _ (by linarith) fun i => ?_),
    (C.le_add15 _ (by linarith) fun i => ?_).trans (add_le_add_left h18 _)⟩
  · linarith [(h6 j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(h6 j hj' _ _ (hx i) hx' (h i) h').1]

end CoreLib.Networks.NSFinsetInlFalse
