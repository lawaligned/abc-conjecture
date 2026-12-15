module

public import Arithmetic.CoreLib.Networks.TameAnd
public import Arithmetic.CoreLib.Networks.CMFieldProperties
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace CoreLib.Networks.NSFin
variable {I : Finset BitIdx}

theorem entropy_top_varT_bitIdx (I : Finset BitIdx) : entropy I (⊤ : VarT BitIdx) = 0 := by
  rw [entropy]
  refine Finset.expect_eq_zero fun a _ => ?_
  simp

open Classical in
private theorem zero_lt_dens_filter (Y : VarT BitIdx) (a : ImpFinSize I) :
    (0 : ℝ) < dens (univ.filter fun b : ImpFinSize I => Y (extend2 I a) (extend2 I b)) := by
  have : (univ.filter fun b : ImpFinSize I => Y (extend2 I a) (extend2 I b)).Nonempty := ⟨a, by simp⟩
  exact_mod_cast this.dens_pos

private theorem ofCoords_extend2_eq_gt (ω : Sample BitIdx) : ofCoords I ω (extend2 I fun n => ω n) :=
  NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => by simp [extend2, hn]

theorem entropy_lt_entropy {Y Y' : VarT BitIdx} (hY : Y.Supported I) (h : Y < Y') : entropy I Y' < entropy I Y := by
  classical
  have hsub : ∀ a : ImpFinSize I, (univ.filter fun b : ImpFinSize I => Y (extend2 I a) (extend2 I b)) ⊆
      univ.filter fun b : ImpFinSize I => Y' (extend2 I a) (extend2 I b) := fun a b hb => by
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    exact h.le hb
  obtain ⟨ω, ω', h', hn⟩ : ∃ ω ω', Y' ω ω' ∧ ¬Y ω ω' := by
    by_contra hc
    push Not at hc
    exact h.not_ge fun _ _ e => hc _ _ e
  have hY' : Y'.Supported I := le_trans hY h.le
  rw [entropy, entropy]
  refine Finset.expect_lt_expect (fun a _ => ?_) ⟨fun n => ω n, mem_univ _, ?_⟩
  · refine neg_le_neg (Real.log_le_log (zero_lt_dens_filter Y a) ?_)
    exact_mod_cast dens_le_dens (hsub a)
  · refine neg_lt_neg (Real.log_lt_log (zero_lt_dens_filter Y _) ?_)
    have : (univ.filter fun b : ImpFinSize I => Y (extend2 I fun n => ω n) (extend2 I b)) ⊂
        univ.filter fun b : ImpFinSize I => Y' (extend2 I fun n => ω n) (extend2 I b) := by
      refine (ssubset_iff_of_subset (hsub _)).2 ⟨fun n => ω' n, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        exact Y'.trans (Y'.symm (hY' (ofCoords_extend2_eq_gt ω))) (Y'.trans h' (hY' (ofCoords_extend2_eq_gt ω')))
      · simp only [mem_filter, mem_univ, true_and]
        exact fun e => hn (Y.trans (hY (ofCoords_extend2_eq_gt ω)) (Y.trans e (Y.symm (hY (ofCoords_extend2_eq_gt ω')))))
    exact_mod_cast dens_lt_dens this

theorem integral_last_zero_eq {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ) (c : Fin q → ℝ)
    (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  have hle : ∀ i : Fin q, E i.succ ≤ E i.castSucc := fun i => hE Fin.castSucc_lt_succ.le
  have hint : ∀ i : Fin q, IntervalIntegrable f volume (E i.castSucc) (E i.succ) := fun i => by
    refine IntervalIntegrable.symm ?_
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)]
    exact (integrableOn_const (by simp)).congr_fun (fun h hh => (hf i h hh).symm) measurableSet_Ioc
  have h6 : ∀ i : Fin q, ∫ h in E i.castSucc..E i.succ, f h = -(c i * (E i.castSucc - E i.succ)) := fun i => by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (hle i),
      setIntegral_congr_fun measurableSet_Ioc (hf i), setIntegral_const, Real.volume_real_Ioc_of_le (hle i),
      smul_eq_mul, mul_comm]
  let a : ℕ → ℝ := fun k => if h : k < q + 1 then E ⟨k, h⟩ else 0
  have ha : ∀ i : Fin q, a i = E i.castSucc ∧ a (i + 1) = E i.succ := fun i =>
    ⟨dite_eq_left (by omega), dite_eq_left (by omega)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := f) (a := a) (n := q)
    fun k hk => by
      rw [(ha ⟨k, hk⟩).1, (ha ⟨k, hk⟩).2]
      exact hint _
  rw [Finset.sum_range, show a 0 = E 0 from dite_eq_left (by omega),
    show a q = E (Fin.last q) from dite_eq_left (by omega)] at hsum
  rw [intervalIntegral.integral_symm, ← hsum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ha i).1, (ha i).2, h6, neg_neg]

structure FinAddOneImpVarT (I : Finset BitIdx) where
  q : ℕ
  Y : Fin (q + 1) → VarT BitIdx
  mono : StrictMono Y
  bot : Y 0 = ofCoords I
  top : Y (Fin.last q) = ⊤

theorem eq286 {S : Set (VarT BitIdx)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S) (hI : ∀ Y ∈ S, VarT.Supported Y I) :
    ∃ c : FinAddOneImpVarT I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  let T : Set (VarT BitIdx) := insert (ofCoords I) (insert ⊤ S)
  have hon : ∀ Y ∈ T, ofCoords I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have hT : IsChain (· ≤ ·) T :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun Y hY _ => .inl (hon Y (.inr hY))
  have : Fintype T := ((hS.insert _).insert _).fintype
  let : LinearOrder T := hT.lt_of_le.linearOrder
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card T = q + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨⟨_, .inl rfl⟩⟩).ne'
  let σ := monoEquivOfFin T hq
  have hm : StrictMono fun m => (σ m : VarT BitIdx) := fun _ _ h => σ.strictMono h
  have hs : ∀ Y ∈ T, ∃ m, (σ m : VarT BitIdx) = Y := fun Y hY => ⟨σ.symm ⟨Y, hY⟩, by simp⟩
  refine ⟨⟨q, fun m => σ m, hm, le_antisymm ?_ (hon _ (σ 0).2), top_le_iff.1 ?_⟩, fun Y hY => hs Y (.inr (.inr hY))⟩
  · obtain ⟨m, e⟩ := hs _ (.inl rfl)
    exact e ▸ hm.monotone (Fin.zero_le m)
  · obtain ⟨m, e⟩ := hs ⊤ (.inr (.inl rfl))
    exact e ▸ hm.monotone (Fin.le_last m)

namespace FinAddOneImpVarT
variable (c : FinAddOneImpVarT I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).Supported I := c.bot.ge.trans (c.mono.monotone (Fin.zero_le m))

def e (i : Fin c.q) : ℝ := entropy I (c.Y i.castSucc) - entropy I (c.Y i.succ)

theorem strictAnti_eq_gt_entropy : StrictAnti fun m => entropy I (c.Y m) := fun m _ h => entropy_lt_entropy (c.on m) (c.mono h)

theorem zero_lt9 (i : Fin c.q) : 0 < c.e i := sub_pos.2 (c.strictAnti_eq_gt_entropy Fin.castSucc_lt_succ)

structure Struct34 (x : VarPath BitIdx) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : VarPath BitIdx} {ξ field47 : Fin c.q → ℝ}

private theorem eq386 (hx : field45 I x) {t : ℝ} (ht : 0 < t) : x.fn70 I t = x t := sup_eq_left.2 (hx.2.pos t ht)

private theorem eq_ofCoords (hx : field45 I x) {t : ℝ} (ht : t ≤ 0) : x.fn70 I t = ofCoords I := by
  rw [VarPath.fn70, hx.1.2 t ht, bot_sup_eq]

theorem aux133 (hx : field45 I x) (h : ∀ t, ∃ m, c.Y m = x.fn70 I t) : ∃ ξ, c.Struct34 x ξ := by
  have key : ∀ i : Fin c.q, ∃ ξ, 0 ≤ ξ ∧ ∀ t, x t ≤ c.Y i.castSucc ↔ t ≤ ξ := fun i => by
    let S := {t | x t ≤ c.Y i.castSucc}
    have h0 : (0 : ℝ) ∈ S := (hx.1.2 0 le_rfl).le.trans bot_le
    obtain ⟨T, hT⟩ := hx.2.high
    have hb : BddAbove S := ⟨T, fun t ht => le_of_not_gt fun hlt => by
      have := (hT.ge.trans (hx.2.mono hlt.le)).trans ht
      rw [← c.top] at this
      exact (c.mono (Fin.castSucc_lt_last i)).not_ge this⟩
    refine ⟨sSup S, le_csSup hb h0, fun t => ⟨fun ht => le_csSup hb ht, fun ht => ?_⟩⟩
    obtain ⟨ε, hε, hl⟩ := hx.2.left (sSup S)
    obtain ⟨s, hs, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩ (sub_lt_self (sSup S) hε)
    exact (hx.2.mono ht).trans ((hl s ⟨hlt, le_csSup hb hs⟩).ge.trans hs)
  choose ξ h0 hξ using key
  refine ⟨ξ, h0, fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [eq386 hx ht] at hm
  exact ⟨m, hm.symm, fun i => by rw [← hξ, ← hm, c.mono.le_iff_le]⟩

theorem zero_zero2 : c.Struct34 VarPath.trivObj 0 where
  nonneg _ := le_rfl
  eq t ht := ⟨Fin.last _, by rw [NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, ite_eq_right ht.not_ge, c.top], fun i =>
    iff_of_false (Fin.castSucc_lt_last i).not_ge ht.not_ge⟩

theorem Struct34.aux48 (h : c.Struct34 x ξ) {y : ℝ} (hy : 0 ≤ y) : c.Struct34 (aux48 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [zero_smul, Networks.aux48, ite_eq_left le_rfl]
    exact zero_zero2
  rw [Networks.aux48, ite_eq_right hy.not_ge]
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, hm, fun i => by rw [hi, div_le_iff₀' hy, Pi.smul_apply, smul_eq_mul]⟩

theorem Struct34.heightFn (h : c.Struct34 x ξ) (hx : field45 I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (entropy I (c.Y i.succ)) (entropy I (c.Y i.castSucc))) : x.heightFn I s = ξ i := by
  have key : ∀ m, s ≤ entropy I (c.Y m) ↔ m ≤ i.castSucc := fun m =>
    ⟨fun hm => le_of_not_gt fun hlt => (hm.trans (c.strictAnti_eq_gt_entropy.antitone
      (Fin.castSucc_lt_iff_succ_le.1 hlt))).not_gt hs.1, fun hm => hs.2.trans (c.strictAnti_eq_gt_entropy.antitone hm)⟩
  have : {t | s ≤ entropy I (x.fn70 I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [Set.mem_ofPred, eq_ofCoords hx ht, ← c.bot, key]
      exact iff_of_true (Fin.zero_le _) (ht.trans (h.nonneg i))
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      rw [Set.mem_ofPred, eq386 hx ht, hm, key, hi, Set.mem_Iic]
  rw [VarPath.heightFn, this, csSup_Iic]

theorem Struct34.innerOn (h : c.Struct34 x ξ) (h' : c.Struct34 x' field47) (hx : field45 I x) (hx' : field45 I x') :
    VarPath.innerOn I x x' = ∑ i, ξ i * field47 i * c.e i := by
  have := integral_last_zero_eq (fun m => entropy I (c.Y m)) c.strictAnti_eq_gt_entropy.antitone
    (fun s => x.heightFn I s * x'.heightFn I s) (fun i => ξ i * field47 i) fun i s hs => by
      rw [h.heightFn hx i hs, h'.heightFn hx' i hs]
  rw [c.top, c.bot, entropy_top_varT_bitIdx] at this
  exact this

open Classical in
theorem Struct34.memZero_image_filter_zero (h : c.Struct34 x ξ) : MemZeroLt x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have key : ∀ i : Fin c.q, m ≤ i.castSucc ↔ m' ≤ i.castSucc := fun i => by
    rw [hi, hi']
    refine ⟨fun hle => ?_, hst.trans⟩
    exact (hE (ξ i) (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i), hs.trans_le hle⟩)).resolve_left hle.not_gt
  have hmm : m = m' := by
    rcases m.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl <;> rcases m'.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · exact le_antisymm ((key i').2 le_rfl) ((key i).1 le_rfl)
    · exact absurd ((key i).1 le_rfl) (Fin.castSucc_lt_last i).not_ge
    · exact absurd ((key i').2 le_rfl) (Fin.castSucc_lt_last i').not_ge
    · rfl
  rw [hm, hm', hmm]

theorem Struct34.mem15 (h : c.Struct34 x ξ) {E : Finset ℝ} (hE : MemZeroLt x E) {i : Fin c.q} (hi : 0 < ξ i) :
    ξ i ∈ E := by
  by_contra hn
  have h6 : ∀ᶠ t in 𝓝[>] ξ i, ∀ e ∈ E, e < ξ i ∨ t ≤ e := (eventually_all_finset E).2 fun e he => by
    rcases lt_trichotomy e (ξ i) with hlt | rfl | hlt
    · exact .of_forall fun _ => .inl hlt
    · exact absurd he hn
    · exact (eventually_le_nhds hlt).filter_mono nhdsWithin_le_nhds |>.mono fun _ ht => .inr ht
  obtain ⟨t, ht, hlt⟩ := (h6.and self_mem_nhdsWithin).exists
  have hlt : ξ i < t := hlt
  obtain ⟨m, hm, h₁⟩ := h.eq _ hi
  obtain ⟨m', hm', h₂⟩ := h.eq t (hi.trans hlt)
  have hmm : m = m' := c.mono.injective (by rw [← hm, ← hm', hE.2 _ t hi hlt.le ht])
  exact hlt.not_ge ((h₂ i).1 (hmm ▸ (h₁ i).2 le_rfl))

end FinAddOneImpVarT

theorem struct_and_struct_field {x x' : VarPath BitIdx} (hx : field45 I x) (hx' : field45 I x') (hc : VarPath.TameAndTame I x x') :
    ∃ (c : FinAddOneImpVarT I) (ξ field47 : Fin c.q → ℝ), c.Struct34 x ξ ∧ c.Struct34 x' field47 := by
  have hfin : ∀ {x : VarPath BitIdx}, field45 I x → (Set.range (x.fn70 I)).Finite := fun {x} hx =>
    (hx.2.finite.image (· ⊔ ofCoords I)).subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, hS⟩ := eq286 (I := I) ((hfin hx).union (hfin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      exacts [hx.tameAnd4.2.2 s t, hc.2.2 s t, (hc.2.2 t s).symm, hx'.tameAnd4.2.2 s t])
    (by rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, hξ⟩ := FinAddOneImpVarT.aux133 hx fun t => hS _ (.inl ⟨t, rfl⟩)
  obtain ⟨field47, h6⟩ := FinAddOneImpVarT.aux133 hx' fun t => hS _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, field47, hξ, h6⟩

end CoreLib.Networks.NSFin
