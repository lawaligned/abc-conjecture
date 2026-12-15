module

public import Arithmetic.CoreLib.Counting.ExistsMidBoolCube

@[expose] public section

namespace CoreLib.Counting.NSWindowExistsRole
open Finset NSExistsFinsetLe Classical
open W (F)
open Comp (Unary encode invFunEncodeLemma_prj encode_invFun_eq_prj encode_lt_pow_prj injective_encode_eq_prj encode_eq_sum_mul_prj)
open Fintype (card)
noncomputable section

def oneEncodeSub (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (encode v : ℤ) - 2 ^ d)

abbrev fn291 (i d : ℕ) := Fin (i + 1) × Fin (d + 1)

def prodFinAdd {i d : ℕ} (φ : fn291 i d → F) : GroupRing := ∏ j : Fin (i + 1), mono j (oneEncodeSub d fun t => φ (j, t))

variable {i d c m D : ℕ}

lemma nrm_prodFin_le_pow (hD : 2 ^ d ≤ D) (φ : fn291 i d → F) : nrm D (prodFinAdd φ) ≤ 2 ^ (i + 1) := by
  refine (nrm_prod_mem_le _ _).trans ?_
  have h : ∀ j : Fin (i + 1), nrm D (mono j (oneEncodeSub d fun t => φ (j, t))) ≤ 2 := fun j => by
    refine nrm_mono_le ?_
    have h1 : ((encode fun t => φ (j, t) : ℕ) : ℤ) < 2 ^ (d + 1) := by exact_mod_cast encode_lt_pow_prj _
    have h2 : (2 : ℤ) ^ d ≤ D := by exact_mod_cast hD
    have h3 : (0 : ℤ) ≤ (encode fun t => φ (j, t) : ℕ) := Int.natCast_nonneg _
    rw [pow_succ] at h1
    simp only [oneEncodeSub]
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ ∏ _j : Fin (i + 1), (2 : ℝ) := prod_le_prod₀ (fun j _ => zero_le_nrm _ _) fun j _ => h j
    _ = 2 ^ (i + 1) := by simp

lemma supportedBetween_zero_add_one (φ : fn291 i d → F) : SupportedBetween 0 (i + 1) (prodFinAdd φ) :=
  SupportedBetween.aux5 fun j _ => supportedBetween_mono _ (Nat.zero_le _) j.2

lemma prod_mono_one_eq {R : Type} [Fintype R] (v : R → ℕ) (a : R → ℤ) :
    ∏ r, mono (v r) (1, a r) = fn200 (∑ r, Finsupp.single (v r) (a r)) := by
  have key : ∀ s : Finset R, ∏ r ∈ s, mono (v r) (1, a r) = fn200 (∑ r ∈ s, Finsupp.single (v r) (a r)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fn200, AddMonoidAlgebra.one_def]
    | insert r s hr ih =>
      rw [prod_insert hr, sum_insert hr, ih]
      simp [mono, fn200, AddMonoidAlgebra.single_mul_single]
  exact key univ

lemma mono_eq_mono_one (i : ℕ) (s : SignType) (a : ℤ) : mono i (s, a) = mono i (1, a) * (s : GroupRing) := by
  cases s <;> simp [mono]

def fn78 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) : Fin (i + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) (fun j => p.1 j + (2 ^ d - c)) (2 ^ d - p.2)

def lemma2 (d c : ℕ) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (a : fn291 i d) : F := invFunEncodeLemma_prj (d + 1) (fn78 d c p a.1) a.2

lemma encode_eq_gt_lemma (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) (j : Fin (i + 1)) :
    encode (fun t => lemma2 d c p (j, t)) = fn78 d c p j := by
  refine encode_invFun_eq_prj (n := d + 1) (k := fn78 d c p j) ?_
  rw [pow_succ]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [fn78, Fin.snoc_last]; omega
  · have := (p.1 j).2
    simp only [fn78, Fin.snoc_castSucc]; omega

lemma lemma_injective (h : c + m < 2 ^ d) : (lemma2 (i := i) (m := m) d c).Injective := by
  intro p q e
  have k : ∀ j, fn78 d c p j = fn78 d c q j := fun j => by rw [← encode_eq_gt_lemma h, ← encode_eq_gt_lemma h, e]
  refine Prod.ext (funext fun j => Fin.ext ?_) (Fin.ext ?_)
  · simpa [fn78] using k j.castSucc
  · have h1 := k (Fin.last i)
    have := p.2.2
    have := q.2.2
    simp only [fn78, Fin.snoc_last] at h1
    omega

lemma prodFin_lemma_eq_sumSingle (h : c + m < 2 ^ d) (p : (Fin i → Fin (2 * c + 1)) × Fin (m + 1)) :
    prodFinAdd (lemma2 d c p) = fn200 (sumSingleSub Fin.val c fun r => p.1 r) * mono i (1, -(p.2.1 : ℤ)) := by
  have h2 := p.2.2
  simp only [prodFinAdd, oneEncodeSub, encode_eq_gt_lemma h, Fin.prod_univ_castSucc, fn78, Fin.snoc_last, Fin.snoc_castSucc, sumSingleSub, ← prod_mono_one_eq]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    rw [Nat.cast_add, Nat.cast_sub (by omega), Fin.val_castSucc]
    congr 2
    push_cast; ring
  · rw [Nat.cast_sub (by omega)]
    congr 2
    push_cast; ring

theorem signType_impAdd_sum_prodFin {w : GroupRing} (hD : 0 < D) (hn : nrm D w ≤ 2 ^ m) (he : SupportedBetween 0 i w) (h : D * m + m < 2 ^ d) :
    ∃ β : (fn291 i d → F) → SignType, ImpAddSingle i (∑ φ, prodFinAdd φ * (β φ : GroupRing)) w := by
  obtain ⟨b, hb⟩ := aux8 (v := (Fin.val : Fin i → ℕ)) Fin.val_injective hD hn
    fun e h1 j h2 => ⟨⟨j, (he e h1 j h2).2⟩, rfl⟩
  refine ⟨Function.extend (lemma2 d (D * m)) (fun p => b p.1 p.2) fun _ => 0, ?_⟩
  convert hb using 1
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (lemma2 d (D * m)) (lemma_injective h) _ _ (fun φ hφ => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hφ]; simp
  · rw [(lemma_injective h).extend_apply, prodFin_lemma_eq_sumSingle h, mono_eq_mono_one i (b p.1 p.2), mul_assoc]

end
end CoreLib.Counting.NSWindowExistsRole
