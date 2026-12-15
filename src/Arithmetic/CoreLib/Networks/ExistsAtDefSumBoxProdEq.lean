module

public import Arithmetic.CoreLib.Networks.HalfPerimeterEqMulRange

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq26
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def prodEqGt (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def boxProdEqGt {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  boxProd (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem boxProd_eq_gt_eq (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    boxProdEqGt B (fun s k => ⟨w k, x s k⟩) = B w x :=
  boxProd_eq_gt_eq2 (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem exists_fin_imp_fin (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, boxProdEqGt B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, powerOf n (boxProd (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := eq_gt2 h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => eq_gt2 (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem powerOf_boxProd_eq_gt (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    powerOf n (boxProd (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = prodEqGt a w x :=
  prod_congr rfl fun k _ => boxProd_eq_gt_eq2 (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem defSum_boxProd_le_add {Q : Type} (F : ImpZeroImp Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (defSumLogStruct (B w) p) ≤ s) (h0 : boxProdEqGt B ≠ 0) :
    F.val (defSumLogStruct (boxProdEqGt B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.zero_le29 _).trans (hB w hw))
    exact h0 (funext fun z => by simp [boxProdEqGt, boxProd])
  have h := F.le_add9 (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.eq52 (ExistsImpEq.sub' (S := boxProdEqGt B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def Eq7 (F : Flat) (p : P → Plane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (defSumLogStruct B p) ≤ s)

theorem powerOf_boxProd_eq_gt_boxProd_add_halfPerimeter {F : Flat} {p : P → Plane} {a : ι → (∀ s, X s) → ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, Eq7 F p (prodEqGt a w) (B w) N E s) :
    Eq7 F p (powerOf n (boxProd (X := fun _ => X) a)) (boxProdEqGt B) N E
      (s + Flat.halfPerimeter p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.boxProd (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := exists_fin_imp_fin z
    · rw [boxProd_eq_gt_eq]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := exists_fin_imp_fin z
    · rw [boxProd_eq_gt_eq, powerOf_boxProd_eq_gt]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.eq_halfPerimeter]
    exact defSum_boxProd_le_add F.toImpZeroImp B p (fun w => (h w).2.2.2) h0

theorem existsAt_defSum_boxProd_eq {F : Flat} (hF : F.Pred35) (p : P → Plane) (a : ι → (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (h6 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, Eq7 F p (prodEqGt a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (h8 : ∀ n > 0, ∀ (w : Fin n → ι) z, |(prodEqGt a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.ExistsAtTopExistsImpFin (defSumLogStruct (boxProd (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.halfPerimeter p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using h6 n hn
  refine ⟨b n, fun ℓ => boxProdEqGt (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := powerOf_boxProd_eq_gt_boxProd_add_halfPerimeter (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (defSumLogStruct (boxProdEqGt (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := exists_fin_imp_fin (X := X) (ι := ι) z
    · exact (powerOf_boxProd_eq_gt a w x).symm ▸ h8 n hn w x
    · rw [show powerOf n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end CoreLib.Networks.NSEq26
