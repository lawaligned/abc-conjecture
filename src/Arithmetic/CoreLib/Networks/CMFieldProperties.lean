module

public import Arithmetic.CoreLib.Sample
import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm
import Arithmetic.CoreLib.Networks.LogProdAbsEq
import Arithmetic.CoreLib.Networks.InjOnAndMemLt
import Arithmetic.CoreLib.Networks.IntegrableOnIoiZeroAnd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks

abbrev ImpFinSize (I : Finset BitIdx) : Type := (n : I) → Fin (Alphabet.size (n : BitIdx))

def CMFieldProperties (I : Finset BitIdx) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → ImpFinSize I // ∀ a, #{i | ω i = a} * Fintype.card (ImpFinSize I) = 2 ^ j}

instance (I : Finset BitIdx) (j : ℕ) : Fintype (CMFieldProperties I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset BitIdx) (j : ℕ) : DecidableEq (CMFieldProperties I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev Struct36 (I : Finset BitIdx) (j : ℕ) : Type := Fin (2 ^ j) → Finset (ImpFinSize I)

variable {I J : Finset BitIdx} {j : ℕ}

open Classical in
def eqEq6 (Y : VarT BitIdx) (a : ImpFinSize I) : Finset (ImpFinSize I) := univ.filter fun b => Y (extend2 I a) (extend2 I b)

def CMFieldProperties.fn225 (Y : VarT BitIdx) (ω : CMFieldProperties I j) : Struct36 I j := fun i => eqEq6 Y (ω.1 i)

def logImageCMFieldProperties (Y : VarT BitIdx) (I : Finset BitIdx) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties.fn225 Y : CMFieldProperties I j → Struct36 I j))

def fn83 (I : Finset BitIdx) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties I j))

def logRatio (j : ℕ) : ℝ := √(2 / 2 ^ j)

def logRatioDivMul (x : VarPath BitIdx) (I : Finset BitIdx) (j : ℕ) : ℝ := logRatio j / 2 * ∫ t in Set.Ioi (0 : ℝ), logImageCMFieldProperties (x t) I j

def MemZeroLt (x : VarPath BitIdx) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties.abs_one_inv_eq (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) (a : ImpFinSize I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (ImpFinSize I) = 2 ^ j := NSAbsEqMul.AbsEqMul.absEq_eq_gt2 ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.abs_one_inv_eq g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties.smul_one_eq_one_inv (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties.smul_eq_gt_inv (Y : VarT BitIdx) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties I j) :
    (g • ω).fn225 Y = fun i => ω.fn225 Y (g⁻¹ i) := rfl

theorem CMFieldProperties.aux471 (h : I ⊆ J) (ω : CMFieldProperties J j) (a : ImpFinSize I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (ImpFinSize I) = 2 ^ j :=
  NSAbsEqMul.AbsEqMul.map ω.2 (NSAbsEqMul.absEq_card_imp_eq h fun n : BitIdx => Fin (Alphabet.size n)) a

def CMFieldProperties.eq52 (h : I ⊆ J) (ω : CMFieldProperties J j) : CMFieldProperties I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.aux471 h⟩

private theorem card_impFin_eq_pow : Fintype.card (ImpFinSize I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_fin_pow_eq (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (ImpFinSize I) := by
  rw [Fintype.card_fin, card_impFin_eq_pow, ← pow_add, Nat.sub_add_cancel h]

private theorem extend2_eq (a : ImpFinSize I) (n : I) : extend2 I a n = a n := dite_eq_left n.2

private theorem injective_extend2_impFin_imp : Function.Injective (extend2 I : ImpFinSize I → Sample BitIdx) := fun a b e =>
  funext fun n => by rw [← extend2_eq a, e, extend2_eq]

private theorem eqEq_eq_eqEq_iff {Y : VarT BitIdx} {a b : ImpFinSize I} : eqEq6 Y a = eqEq6 Y b ↔ Y (extend2 I a) (extend2 I b) := by
  simp only [eqEq6, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem CMFieldProperties.eq_iff_extend2_one_extend2_one {Y : VarT BitIdx} {ω ω' : CMFieldProperties I j} :
    ω.fn225 Y = ω'.fn225 Y ↔ ∀ i, Y (extend2 I (ω.1 i)) (extend2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties.fn225, eqEq_eq_eqEq_iff]

theorem CMFieldProperties.nonempty6 (h : #I ≤ j) : Nonempty (CMFieldProperties I j) := by
  obtain ⟨ω, hω⟩ := NSAbsEqMul.absEq_card (card_fin_pow_eq h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := NSAbsEqMul.AbsEqMul.aux93 ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem memZero {x : VarPath BitIdx} (hx : x.IsTame) : ∃ E, MemZeroLt x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : VarT BitIdx) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra h6
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have h8 : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => h6 <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, h8⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ h8
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem MemZeroLt.mono {x : VarPath BitIdx} {E E' : Finset ℝ} (h : MemZeroLt x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    MemZeroLt x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem CMFieldProperties.injective_bot_cMFieldProperties_imp : Function.Injective (CMFieldProperties.fn225 ⊥ : CMFieldProperties I j → Struct36 I j) :=
  fun _ _ e => Subtype.ext (funext fun i => injective_extend2_impFin_imp (CMFieldProperties.eq_iff_extend2_one_extend2_one.1 e i))

theorem CMFieldProperties.eq555 {Y Y' : VarT BitIdx} (h : Y ≤ Y') {ω ω' : CMFieldProperties I j} (e : ω.fn225 Y = ω'.fn225 Y) :
    ω.fn225 Y' = ω'.fn225 Y' :=
  CMFieldProperties.eq_iff_extend2_one_extend2_one.2 fun i => h (CMFieldProperties.eq_iff_extend2_one_extend2_one.1 e i)

theorem CMFieldProperties.eq_iff_eq (h : I ⊆ J) {Y : VarT BitIdx} (hY : Y.Supported I) (ω ω' : CMFieldProperties J j) :
    ω.fn225 Y = ω'.fn225 Y ↔ (ω.eq52 h).fn225 Y = (ω'.eq52 h).fn225 Y := by
  have hres (η : CMFieldProperties J j) (i) : Y (extend2 J (η.1 i)) (extend2 I ((η.eq52 h).1 i)) :=
    hY (NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => (extend2_eq _ ⟨n, h hn⟩).trans (extend2_eq ((η.eq52 h).1 i) ⟨n, hn⟩).symm)
  simp only [CMFieldProperties.eq_iff_extend2_one_extend2_one]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem logImage_top_eq_zero : logImageCMFieldProperties ⊤ I j = 0 := by
  have h : #(univ.image (CMFieldProperties.fn225 ⊤ : CMFieldProperties I j → Struct36 I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact CMFieldProperties.eq_iff_extend2_one_extend2_one.2 fun _ => trivial
  rw [logImageCMFieldProperties]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem of_exists_varT (I : Finset BitIdx) : ∃ C : ℝ, ∀ (Y : VarT BitIdx) (j : ℕ), #I ≤ j →
    |logImageCMFieldProperties Y I j - 2 ^ j * entropy I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (ImpFinSize I), fun Y j hj => ?_⟩
  have h := NSAbsEqMul.aux163 (by positivity) (card_fin_pow_eq hj) (eqEq6 Y : ImpFinSize I → Finset (ImpFinSize I))
  have h6 : (NSAbsEqMul.fn129 (Fin (2 ^ j)) (ImpFinSize I) (2 ^ j)).image (eqEq6 Y ∘ ·) =
      univ.image (CMFieldProperties.fn225 Y : CMFieldProperties I j → Struct36 I j) := by
    ext z
    simp only [mem_image, NSAbsEqMul.mem_iff_absEq, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have h8 (a : ImpFinSize I) : ({b | eqEq6 Y b = eqEq6 Y a} : Finset (ImpFinSize I)) = eqEq6 Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, eqEq_eq_eqEq_iff]
    simp only [eqEq6, mem_filter, mem_univ, true_and]
  have h9 : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, h6] at h
  simp only [h8, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem logRatio_eq_logRatio_div {x : VarPath BitIdx} (hx : x.IsTame) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : MemZeroLt x (univ.image fun α : Fin n => e α.succ)) (I : Finset BitIdx) (j : ℕ) :
    logRatioDivMul x I j = logRatio j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logImageCMFieldProperties (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have h6 (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [logRatioDivMul, ← h0, (NSAbsEqMul.integrableOn_ioi_zero_and e he.monotone (fun α => logImageCMFieldProperties (x (e α.succ)) I j)
    (fun α t ht => by rw [h6 α t ht]) fun t ht => by rw [htop t ht, logImage_top_eq_zero]).2]

theorem eq339 (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → VarT BitIdx) (hY : Monotone Y) (h0 : Y 0 ≤ ofCoords I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logImageCMFieldProperties (Y i.castSucc) I j - logImageCMFieldProperties (Y i.succ) I j) ∧
      ∀ m ω ω', ω.fn225 (Y m) = ω'.fn225 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties.nonempty6 hj
  have hinv (m) : NSAbsEqMul.SmulEqSmul (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties.fn225 (Y m) : CMFieldProperties I j → Struct36 I j) :=
    fun g ω ω' => by
      simp only [CMFieldProperties.eq_iff_extend2_one_extend2_one, CMFieldProperties.smul_one_eq_one_inv]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (CMFieldProperties.fn225 (Y 0) : CMFieldProperties I j → Struct36 I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (extend2_eq _ n).symm.trans <|
      (NeZeroImp.ofCoords_iff_mem_eq.1 (h0 (CMFieldProperties.eq_iff_extend2_one_extend2_one.1 e i)) n n.2).trans (extend2_eq _ n)
  obtain ⟨n, e, hn, he⟩ := NSAbsEqMul.eq339 (fun m => (CMFieldProperties.fn225 (Y m) : CMFieldProperties I j → Struct36 I j)) hinv
    (fun i _ _ => CMFieldProperties.eq555 (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => CMFieldProperties.eq_iff_extend2_one_extend2_one.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (CMFieldProperties.fn225 (Y m) : CMFieldProperties I j → Struct36 I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have h6 : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [logImageCMFieldProperties, logImageCMFieldProperties, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 h6) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem extend2_eq_extend2 {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (ImpFinSize I), ∀ a, extend2 I (τ a) = g (extend2 I a) := by
  let f (a : ImpFinSize I) : ImpFinSize I := fun n => g (extend2 I a) n
  have hf (a) : extend2 I (f a) = g (extend2 I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact extend2_eq (f a) ⟨n, hn⟩
    · rw [NeZeroImp.offPart_iff_not_mem_eq.1 (hg.1 _) n hn, extend2, extend2, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => injective_extend2_impFin_imp (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem eq_eq9 {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties I j ≃ CMFieldProperties I j, ∀ (Y : VarT BitIdx) ω ω',
      (e ω).fn225 (Y.move g) = (e ω').fn225 (Y.move g) ↔ ω.fn225 Y = ω'.fn225 Y := by
  obtain ⟨τ, hτ⟩ := extend2_eq_extend2 hg
  let act (σ : Equiv.Perm (ImpFinSize I)) (ω : CMFieldProperties I j) : CMFieldProperties I j := ⟨fun i => σ (ω.1 i), NSAbsEqMul.AbsEqMul.absEq_eq_gt ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [CMFieldProperties.eq_iff_extend2_one_extend2_one, CMFieldProperties.eq_iff_extend2_one_extend2_one]
  refine forall_congr' fun i => ?_
  change (Y.move g) (extend2 I (τ (ω.1 i))) (extend2 I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, NeZeroImp.move_iff_symm, g.symm_apply_apply, g.symm_apply_apply]

theorem renaming2 {g : Equiv.Perm (Sample BitIdx)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  NeZeroImp.renaming2 hg h

end CoreLib.Networks
