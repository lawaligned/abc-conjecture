module

public import Arithmetic.CoreLib.Networks.MoveFintypeImp
public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

noncomputable section
namespace CoreLib.Networks.NSAddTrivObj
variable {I I' : Finset BitIdx} {x x' : VarPath BitIdx}

theorem renaming_symm {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, offPart I (g.symm ω) ω := fun ω => (offPart I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : Sample BitIdx := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : ofCoords I η (g.symm ω') := NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [NeZeroImp.ofCoords_iff_mem_eq.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (NeZeroImp.ofCoords_iff_mem_eq.1 e n hn).symm
    · rw [NeZeroImp.offPart_iff_not_mem_eq.1 (hg.1 η) n hn, ← NeZeroImp.offPart_iff_not_mem_eq.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem ofCoords_offPart_eq_bot (I : Finset BitIdx) : ofCoords I ⊓ offPart I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [NeZeroImp.ofCoords_iff_mem_eq.1 e.1 n hn, NeZeroImp.offPart_iff_not_mem_eq.1 e.2 n hn]

theorem field172 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → VarT.Supported (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : field45 I x := by
  have on : x.Tame I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [VarPath.fn70, neg t ht, bot_sup_eq, ofCoords_offPart_eq_bot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem field180 (h : field45 I x) (hI : I ⊆ I') : field45 I' x := ⟨h.1, NeZeroImp.tame h.2 hI⟩

theorem field_trivObj2 (I : Finset BitIdx) : field45 I VarPath.trivObj :=
  field180 ⟨⟨⟨∅, NeZeroImp.trivObj_varPath_tame⟩, fun t ht => by rw [NeZeroImp.trivObj_varPath_eq_le_zero_bot_top, ite_eq_left ht]⟩, NeZeroImp.trivObj_varPath_tame⟩
    (Finset.empty_subset I)

theorem field_rescaleBy (h : field45 I x) {y : ℝ} (hy : 0 < y) : field45 I (x.rescaleBy y) := by
  refine field172 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [VarPath.rescaleBy, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem aux_zero_eq_trivObj (x : VarPath BitIdx) : aux48 x 0 = VarPath.trivObj := ite_eq_left le_rfl

theorem field_aux (h : field45 I x) (y : ℝ) : field45 I (aux48 x y) := by
  unfold aux48
  split_ifs with hy
  exacts [field_trivObj2 I, field_rescaleBy h (not_le.1 hy)]

theorem aux_posPath (h : x.PosPath) (y : ℝ) : (aux48 x y).PosPath :=
  let ⟨_, on⟩ := h.1
  (field_aux ⟨h, on⟩ y).1

private theorem field_add (h : field45 I x) (h' : field45 I x') : field45 I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [VarPath.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine field172 (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have imp2 := hs.1
    simp only [sub_lt_comm, lt_min_iff] at imp2
    rw [pos s (by linarith [imp2.1]), pos t ht, eq s ⟨by linarith [imp2.2.1], hs.2⟩,
      eq' s ⟨by linarith [imp2.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem field_union_add (h : field45 I x) (h' : field45 I' x') : field45 (I ∪ I') (x.add x') :=
  field_add (field180 h Finset.subset_union_left) (field180 h' Finset.subset_union_right)

theorem field_move (h : field45 I x) {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) : field45 I (x.move g) := by
  have on := NeZeroImp.move_tame h.2 hg (renaming_symm hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [VarPath.move, h.1.2 t ht]
  exact (NeZeroImp.toOrderIsoMoveSymm g).map_bot

theorem add_trivObj_eq_and (x : VarPath BitIdx) : x.add VarPath.trivObj = x ∧ VarPath.trivObj.add x = x := by
  constructor <;> funext t <;> rw [VarPath.add, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top] <;> split_ifs <;> simp

theorem move_eq (g : Equiv.Perm (Sample BitIdx)) : (VarPath.trivObj : VarPath BitIdx).move g = VarPath.trivObj := by
  funext t
  rw [VarPath.move, NeZeroImp.trivObj_varPath_eq_le_zero_bot_top]
  split_ifs
  exacts [(NeZeroImp.toOrderIsoMoveSymm g).map_bot, (NeZeroImp.toOrderIsoMoveSymm g).map_top]

theorem aux_move_eq_aux (x : VarPath BitIdx) (g : Equiv.Perm (Sample BitIdx)) (y : ℝ) : aux48 (x.move g) y = (aux48 x y).move g := by
  unfold aux48
  split_ifs
  exacts [(move_eq g).symm, rfl]

theorem aux_add_eq_aux_add_aux (x x' : VarPath BitIdx) (y : ℝ) : aux48 (x.add x') y = (aux48 x y).add (aux48 x' y) := by
  unfold aux48
  split_ifs with hy
  · exact (add_trivObj_eq_and _).1.symm
  · funext t
    simp only [VarPath.add, VarPath.rescaleBy, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem tameAnd (h : x.Tame I) : VarPath.TameAndTame I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem zero_le_entropy (I : Finset BitIdx) (Y : VarT BitIdx) : 0 ≤ entropy I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem zero_le_innerOn (I : Finset BitIdx) (x : VarPath BitIdx) : 0 ≤ VarPath.innerOn I x x :=
  intervalIntegral.integral_nonneg (zero_le_entropy I _) fun _ _ => mul_self_nonneg _

end CoreLib.Networks.NSAddTrivObj
