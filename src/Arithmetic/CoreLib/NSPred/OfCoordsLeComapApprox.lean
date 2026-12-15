module

public import Arithmetic.CoreLib.NSPred.PrOfEqGtNe
public import Arithmetic.CoreLib.VarPath.NormPowEqInnerOnImports
public import Arithmetic.CoreLib.NeZeroImp.ToOrderIsoMoveSymm

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace CoreLib
set_option warn.classDefReducibility false

def CoordIdx.one7 (n : CoordIdx) (j : ℕ) : BitIdx := Nat.pair (Nat.pair n.1 n.2) j
def CoordIdx.aux8 (k : ℕ) (ω : Sample BitIdx) (n : CoordIdx) : ℕ :=
  ∑ j ∈ Finset.range k, (ω (n.one7 j) : ℕ) * 2 ^ (k - 1 - j)

namespace NSPred3
def arrowCongrRevPermRefl (k : ℕ) : (Fin k → Fin 2) ≃ Fin (2 ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl _)).trans finFunctionFinEquiv

theorem aux_eq_arrowCongr_eq (k : ℕ) (ω : Sample BitIdx) (n : CoordIdx) :
    CoordIdx.aux8 k ω n = arrowCongrRevPermRefl k fun j => ω (n.one7 j) := by
  rw [CoordIdx.aux8, arrowCongrRevPermRefl, Equiv.trans_apply, finFunctionFinEquiv_apply, ← Finset.sum_range_reflect,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e₁ : k - 1 - (k - 1 - j) = j := by omega
  have e₂ : k - 1 - j = j.rev := by rw [Fin.val_rev]; omega
  rw [e₁, e₂]
  rfl

theorem aux_lt_pow (k : ℕ) (ω : Sample BitIdx) (n : CoordIdx) : CoordIdx.aux8 k ω n < 2 ^ k := by
  rw [aux_eq_arrowCongr_eq]; exact Fin.is_lt _
end NSPred3

theorem CoordIdx.size_mul_aux_div (k : ℕ) (ω : Sample BitIdx) (n : CoordIdx) :
    Alphabet.size n * CoordIdx.aux8 k ω n / 2 ^ k < Alphabet.size n :=
  Nat.div_lt_of_lt_mul (by
    rw [mul_comm (2 ^ k)]
    exact Nat.mul_lt_mul_of_pos_left (NSPred3.aux_lt_pow k ω n) (Nat.pos_of_ne_zero (NeZero.ne _)))
def CoordIdx.approx (k : ℕ) (ω : Sample BitIdx) : Sample CoordIdx := fun n => ⟨_, CoordIdx.size_mul_aux_div k ω n⟩
def CoordIdx.fn190 (k : ℕ) (I : Finset CoordIdx) : Finset BitIdx := I.biUnion fun n => (Finset.range k).image n.one7
def VarPath.pull (k : ℕ) (x : VarPath CoordIdx) : VarPath BitIdx :=
  fun t => if t ≤ 0 then ⊥ else Setoid.comap (CoordIdx.approx k) (x t)

namespace NSPred3
open ImpAbbrevAbbrevAux
variable {I I' : Finset CoordIdx} {J : Finset BitIdx} {k k' : ℕ}

theorem eq_and_eq3 {n n' : CoordIdx} {j j' : ℕ} (h : n.one7 j = n'.one7 j') : n = n' ∧ j = j' := by
  obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h
  obtain ⟨h₃, h₄⟩ := Nat.pair_eq_pair.1 h₁
  exact ⟨Prod.ext h₃ h₄, h₂⟩

theorem mem_iff_exists_mem {b : BitIdx} : b ∈ CoordIdx.fn190 k I ↔ ∃ n ∈ I, ∃ j < k, n.one7 j = b := by
  simp [CoordIdx.fn190]

theorem subset3 (hk : k ≤ k') (hI : I ⊆ I') : CoordIdx.fn190 k I ⊆ CoordIdx.fn190 k' I' := fun _ hb =>
  let ⟨n, hn, j, hj, e⟩ := mem_iff_exists_mem.1 hb
  mem_iff_exists_mem.2 ⟨n, hI hn, j, hj.trans_le hk, e⟩

theorem ofCoords_le_comap_approx (tendstoAtTop : CoordIdx.fn190 k I ⊆ J) : ofCoords J ≤ Setoid.comap (CoordIdx.approx k) (ofCoords I) := by
  intro ω ω' e
  refine NeZeroImp.ofCoords_iff_mem_eq.2 fun n hn => Fin.ext ?_
  have : CoordIdx.aux8 k ω n = CoordIdx.aux8 k ω' n := Finset.sum_congr rfl fun j hj => by
    rw [NeZeroImp.ofCoords_iff_mem_eq.1 e _ (tendstoAtTop (mem_iff_exists_mem.2 ⟨n, hn, j, Finset.mem_range.1 hj, rfl⟩))]
  simp only [CoordIdx.approx, this]

def prOfImpFinSize {N : Type} [Alphabet N] [DecidableEq N] (J : Finset N) (p : Sample N → Prop) : ℝ :=
  prOf fun a : (n : J) → Fin (Alphabet.size (n : N)) => p (extend2 J a)

theorem prOf_eq_gt_mem_aux_eq_prod (tendstoAtTop : CoordIdx.fn190 k I ⊆ J) (p : CoordIdx → ℕ → Prop) :
    prOfImpFinSize J (fun ω => ∀ n ∈ I, p n (CoordIdx.aux8 k ω n)) = ∏ n ∈ I, prOf fun d : Fin (2 ^ k) => p n d := by
  have mem : ∀ (n : I) (j : Fin k), (n : CoordIdx).one7 j ∈ J := fun n j => tendstoAtTop (mem_iff_exists_mem.2 ⟨n, n.2, j, j.2, rfl⟩)
  let e : I × Fin k → J := fun q => ⟨_, mem q.1 q.2⟩
  have inj : Function.Injective e := fun q q' h =>
    have := eq_and_eq3 (congrArg Subtype.val h)
    Prod.ext (Subtype.ext this.1) (Fin.ext this.2)
  let f : (J → Fin 2) →+ (I → Fin k → Fin 2) := ⟨⟨fun a n j => a (e (n, j)), rfl⟩, fun _ _ => rfl⟩
  have surj : Function.Surjective f := fun u =>
    ⟨Function.extend e (fun q => u q.1 q.2) 0, funext₂ fun n j => inj.extend_apply (fun q => u q.1 q.2) 0 (n, j)⟩
  rw [← Finset.prod_coe_sort I]
  simp only [fun n : I => (prOf_eq_gt_eq3 (arrowCongrRevPermRefl k) fun d => p n d).symm]
  rw [← prOf_imp_eq_gt, ← prOf_eq_gt_eq_prOf f surj]
  refine prOf_eq_prOf2 fun a => ?_
  refine Subtype.forall'.trans (forall_congr' fun n => ?_)
  rw [aux_eq_arrowCongr_eq]
  have : (fun j : Fin k => extend2 J a ((n : CoordIdx).one7 j)) = f a n := funext fun j => dite_eq_left (mem n j)
  rw [this]

theorem prOf_fin_eq_gt {q m c : ℕ} (hm : 0 < m) (hc : c < q) : prOf (fun d : Fin m => q * d / m = c) =
    ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ / m - ⌈(c / q : ℝ) * m⌉₊ / m := by
  have hq : (0 : ℝ) < q := by exact_mod_cast (Nat.zero_le c).trans_lt hc
  have key : ∀ a d : ℕ, ⌈(a / q : ℝ) * m⌉₊ ≤ d ↔ a ≤ q * d / m := fun a d => by
    rw [Nat.ceil_le, Nat.le_div_iff_mul_le hm, div_mul_eq_mul_div, div_le_iff₀ hq, mul_comm q]
    norm_cast
  have le : ⌈(c / q : ℝ) * m⌉₊ ≤ ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ := Nat.ceil_mono (by gcongr; omega)
  have top : ⌈((c + 1 : ℕ) / q : ℝ) * m⌉₊ ≤ m := (key _ _).2 (by rw [Nat.mul_div_cancel _ hm]; omega)
  rw [eq218, Fintype.card_fin, ← sub_div, ← Nat.cast_sub le, ← Nat.card_Ico]
  congr 2
  refine Finset.card_bij (fun d _ => (d : ℕ)) (fun d hd => ?_) (fun _ _ _ _ e => Fin.ext e) fun d hd => ?_
  · rw [Finset.mem_Ico, ← not_le, key, key, (Finset.mem_filter.1 hd).2]
    omega
  · have hd' := Finset.mem_Ico.1 hd
    refine ⟨⟨d, hd'.2.trans_le top⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← not_le, key, key] at hd'
    change q * d / m = c
    omega

theorem tendsto_eq_gt_prOf {q c : ℕ} (hc : c < q) :
    Tendsto (fun k : ℕ => prOf fun d : Fin (2 ^ k) => q * d / 2 ^ k = c) atTop (𝓝 (1 / q)) := by
  have pow : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have lim : ∀ a : ℕ, Tendsto (fun k : ℕ => (⌈(a / q : ℝ) * (2 ^ k : ℕ)⌉₊ : ℝ) / (2 ^ k : ℕ)) atTop
      (𝓝 (a / q)) := fun a => (tendsto_nat_ceil_mul_div_atTop (by positivity)).comp pow
  simp only [fun k => prOf_fin_eq_gt (Nat.two_pow_pos k) hc]
  convert (lim (c + 1)).sub (lim c) using 2
  push_cast
  ring

theorem tendsto_eq_gt_prOf_eq_gt_ofCoords (I : Finset CoordIdx) (s3 : Sample CoordIdx) :
    Tendsto (fun k => prOfImpFinSize (CoordIdx.fn190 k I) fun ω => ofCoords I (CoordIdx.approx k ω) s3) atTop
      (𝓝 (1 / Fintype.card ((n : I) → Fin (Alphabet.size (n : CoordIdx))))) := by
  have : ∀ k, (prOfImpFinSize (CoordIdx.fn190 k I) fun ω => ofCoords I (CoordIdx.approx k ω) s3) =
      ∏ n ∈ I, prOf fun d : Fin (2 ^ k) => Alphabet.size n * d / 2 ^ k = s3 n := fun k => by
    rw [← prOf_eq_gt_mem_aux_eq_prod subset_rfl fun n d => Alphabet.size n * d / 2 ^ k = s3 n]
    exact prOf_eq_prOf2 fun a => NeZeroImp.ofCoords_iff_mem_eq.trans (forall₂_congr fun n _ => Fin.ext_iff)
  simp only [this]
  convert tendsto_finsetProd I fun n _ => tendsto_eq_gt_prOf (s3 n).2 using 2
  rw [← Finset.prod_coe_sort I]
  simp

theorem aux_add_one_eq (k : ℕ) (ω : Sample BitIdx) (n : CoordIdx) :
    CoordIdx.aux8 (k + 1) ω n = 2 * CoordIdx.aux8 k ω n + ω (n.one7 k) := by
  rw [CoordIdx.aux8, Finset.sum_range_succ, CoordIdx.aux8, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have : k + 1 - 1 - j = k - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
    rw [this]
    ring
  · simp

theorem aux_mul_pow_le (k i : ℕ) (ω : Sample BitIdx) (n : CoordIdx) : CoordIdx.aux8 k ω n * 2 ^ i ≤ CoordIdx.aux8 (k + i) ω n ∧
    CoordIdx.aux8 (k + i) ω n < (CoordIdx.aux8 k ω n + 1) * 2 ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have : (ω (n.one7 (k + i)) : ℕ) < 2 := Fin.is_lt _
    rw [← add_assoc, aux_add_one_eq, pow_succ, ← mul_assoc, ← mul_assoc]
    omega

theorem range_filter_eq_gt {f : ℕ → ℕ} (hf : Monotone f) (m : ℕ) :
    #((Finset.range m).filter fun d => f d ≠ f (d + 1)) ≤ f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := hf (Nat.le_succ m)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · exact (Finset.card_insert_le _ _).trans (by simp only [Nat.succ_eq_add_one] at this; omega)
    · exact ih.trans this

theorem prOf_eq_gt_approx (hk : k ≤ k') {n : CoordIdx} (tendstoAtTop : CoordIdx.fn190 k {n} ⊆ J) :
    prOfImpFinSize J (fun ω => CoordIdx.approx k ω n ≠ CoordIdx.approx k' ω n) ≤ Alphabet.size n / 2 ^ k := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  set f : ℕ → ℕ := fun d => Alphabet.size n * d / 2 ^ k with hf
  have mono : Monotone f := fun a b h => Nat.div_le_div_right (Nat.mul_le_mul_left _ h)
  have scale : ∀ d, f d = Alphabet.size n * (d * 2 ^ i) / 2 ^ (k + i) := fun d => by
    rw [pow_add, ← mul_assoc, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos i)]
  calc prOfImpFinSize J (fun ω => CoordIdx.approx k ω n ≠ CoordIdx.approx (k + i) ω n)
      ≤ prOfImpFinSize J fun ω => ∀ n' ∈ ({n} : Finset CoordIdx), f (CoordIdx.aux8 k ω n') ≠ f (CoordIdx.aux8 k ω n' + 1) := by
        refine prOf_le_prOf fun a ne n' hn' e => ne (Fin.ext ?_)
        obtain rfl := Finset.mem_singleton.1 hn'
        obtain ⟨h₁, h₂⟩ := aux_mul_pow_le k i (extend2 J a) n'
        refine le_antisymm ((scale _).trans_le ?_) (le_trans ?_ ((scale _).symm.trans e.symm).le)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₁)
        · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ h₂.le)
    _ = prOf fun d : Fin (2 ^ k) => f d ≠ f (d + 1) := by
        rw [prOf_eq_gt_mem_aux_eq_prod tendstoAtTop fun _ d => f d ≠ f (d + 1), Finset.prod_singleton]
    _ ≤ Alphabet.size n / 2 ^ k := by
        have := range_filter_eq_gt mono (2 ^ k)
        rw [show f (2 ^ k) = Alphabet.size n from Nat.mul_div_cancel _ (Nat.two_pow_pos k),
          Finset.card_filter, Finset.sum_range, ← Finset.card_filter] at this
        rw [eq218, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        gcongr

theorem prOf_eq_gt_not_ofCoords_approx_le (hk : k ≤ k') (tendstoAtTop : CoordIdx.fn190 k I ⊆ J) :
    prOfImpFinSize J (fun ω => ¬ ofCoords I (CoordIdx.approx k ω) (CoordIdx.approx k' ω)) ≤ (∑ n ∈ I, Alphabet.size n : ℝ) / 2 ^ k := by
  rw [Finset.sum_div]
  refine le_trans (prOf_le_prOf fun a h => ?_) ((prOf_eq_gt_exists I fun n a =>
    CoordIdx.approx k (extend2 J a) n ≠ CoordIdx.approx k' (extend2 J a) n).trans (Finset.sum_le_sum fun n hn =>
      prOf_eq_gt_approx hk ((subset3 le_rfl (Finset.singleton_subset_iff.2 hn)).trans tendstoAtTop)))
  simpa [NeZeroImp.ofCoords_iff_mem_eq] using h

end NSPred3
end CoreLib
