module
public import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff
public import Support.NSAux.NSRenameEqGt.RenameEqGtZero

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.FactPrimeLtImp
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {d n : ℕ}

def fn255 (v : VarT fun _ : Fin d => n) : NSAux32.V d := v.1

theorem injective_varT_fin_eq : Function.Injective (fn255 : VarT (fun _ : Fin d => n) → NSAux32.V d) := Subtype.val_injective

theorem indWt_univ_finset_eq_one {ι : Type} [Fintype ι] [DecidableEq ι] : indWt (Finset.univ : Finset ι) = 1 := by
  funext l
  simp [indWt]

theorem weight_mapDomain_eq_eq (a : Mon fun _ : Fin d => n) :
    (Finsupp.weight (NSAux32.pow5 p) (a.mapDomain fn255) : ℝ) = wdeg p 1 a * ((p : ℝ) ^ n / p) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := weight_oneMem_mul_eq (p := p) (dep := fun _ : Fin d => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have e : Finsupp.weight (NSAux32.pow5 p) (a.mapDomain fn255) = Finsupp.weight (oneMemPow p n Finset.univ) a := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj injective_varT_fin_eq]
    simp [oneMemPow, NSAux32.pow5, fn255]
  rw [e, ← mul_div_assoc, ← indWt_univ_finset_eq_one, ← h, mul_div_cancel_right₀ _ hp]

variable {K : Type} [Field K]

theorem eq_mapDomain {Q : Alg K fun _ : Fin d => n} {b : NSAux32.V d →₀ ℕ} (hb : b ∈ (rename fn255 Q).support) :
    ∃ a ∈ Q.support, b = a.mapDomain fn255 := by
  classical
  rw [support_rename_of_injective injective_varT_fin_eq, Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨a, ha, rfl⟩

theorem pred_pow_mul_pow {N : ℝ} {Q : Alg K fun _ : Fin d => n} (hQ : Q ∈ wtLE p _ K 1 N) :
    NSAux32.Pred19 (NSAux32.pow5 p) ⌊N * ((p : ℝ) ^ n / p)⌋₊ (rename fn255 Q) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := eq_mapDomain hb
  refine Nat.le_floor ?_
  rw [weight_mapDomain_eq_eq]
  exact mul_le_mul_of_nonneg_right (mem_wtLE_dep_iff.1 hQ a ha) (by positivity)

theorem memSupport_pow_mul_pow {θ : ℝ} (hθ : 0 < θ) {Q : Alg K fun _ : Fin d => n} (hQ : Q ∈ wtGT p _ K 1 θ) :
    NSAux32.MemSupportLe (NSAux32.pow5 p) (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) (rename fn255 Q) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  intro b hb
  obtain ⟨a, ha, rfl⟩ := eq_mapDomain hb
  refine Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 ?_)
  rw [weight_mapDomain_eq_eq]
  exact mul_lt_mul_of_pos_right (mem_wtGT_dep_iff.1 hQ a ha) (by positivity)

theorem rename_mem_supported_abs (Q : Alg K fun _ : Fin d => n) :
    rename fn255 Q ∈ supported K {v : NSAux32.V d | NSAux32.mulAddOneSectionWitt v < n * d} := by
  classical
  rw [mem_supported]
  intro v fn94
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (vars_rename fn255 Q (Finset.mem_coe.1 fn94))
  have h1 : u.1.2 + 1 ≤ n := u.2
  have h2 := u.1.1.2
  have h3 := Nat.mul_le_mul_right d h1
  change u.1.2 * d + u.1.1 < n * d
  rw [add_mul] at h3
  omega

theorem trans_rename_eq_rename (z : WittPt p (Fin d) K) (Q : Alg K fun _ : Fin d => n) :
    NSAux32.trans z (rename fn255 Q) = rename fn255 (translate _ K z Q) := by
  have e : NSAux32.trans z (rename fn255 Q) =
      ev K (fun _ : Fin d => n) (fun i => NSAux32.fn274 p K (MvPolynomial (NSAux32.V d) K) (z i) + NSAux32.genPt p K i) Q := by
    rw [NSAux32.trans, NSAux32.ev, aeval_rename]
    rfl
  rw [e, translate, eq_map_ringHom]
  refine DFunLike.congr_fun (eq152 fun i => ?_) Q
  rw [WittPt.map_add_eq_map, Pi.add_apply, map_add, map_add]
  congr 1
  · congr 1
    ext j : 1
    simp [WittPt.map, NSAux32.fn274]
  · refine TruncatedWittVector.ext fun j => ?_
    have hX := rename_X (R := K) fn255 (⟨(i, j), j.2⟩ : VarT fun _ : Fin d => n)
    refine Eq.trans ?_ (hX.symm.trans ?_) <;> simp [WittVector.coeff_truncate, WittPt.map, genPt, NSAux32.genPt, j.2, fn255]

omit [Fact p.Prime] in
theorem eq_zero12 [CharP K p] {D : ℕ} (hD : D < p) {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (h : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ D) → eval (fun i => (ω i : K)) H = 0) : H = 0 := by
  classical
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have ha' : a < D + 1 := by simpa using ha
    have hb' : b < D + 1 := by simpa using hb
    exact CharP.natCast_injOn_Iio K p (show a < p by omega) (show b < p by omega) hab
  refine eq_zero_of_eval_zero_at_prod_finset H (fun _ => (Finset.range (D + 1)).image fun k : ℕ => (k : K))
    (fun i => ?_) fun x hx => ?_
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans hH)
  · choose k hk hkx using fun i => Finset.mem_image.1 (hx i)
    have := h (fun i => k i) fun i => by
      have := Finset.mem_range.1 (hk i)
      omega
    simpa [hkx] using this

theorem fn167 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : Alg K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ wtLE p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ vanishAt _ K (intPt p K ω) 1 θ) → Q = 0 := by
  obtain ⟨D, hD⟩ := NSAux32.constantCoeff_eq_zero_of_exists_field (n * d) M
  refine ⟨D, fun p _ h6 K _ _ _ N θ Q hθ hN hQ hω => ?_⟩
  by_contra h8
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n / p := by positivity
  have h9 : ⌊N * ((p : ℝ) ^ n / p)⌋₊ ≤ M * (⌊θ * ((p : ℝ) ^ n / p)⌋₊ + 1) := by
    refine Nat.floor_le_of_le ?_
    have h1 := (Nat.lt_floor_add_one (θ * ((p : ℝ) ^ n / p))).le
    calc N * ((p : ℝ) ^ n / p) ≤ M * θ * ((p : ℝ) ^ n / p) := mul_le_mul_of_nonneg_right hN hq
      _ = M * (θ * ((p : ℝ) ^ n / p)) := mul_assoc _ _ _
      _ ≤ _ := by
        push_cast
        exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
  obtain ⟨H, hH, x2, x3⟩ := hD (NSAux32.struct_pow_mulAdd_eq (p := p) (n := d) (k := K)) (rename fn255 Q) _ _
    (fun h => h8 (rename_injective fn255 injective_varT_fin_eq (by simpa using h))) (rename_mem_supported_abs Q) (pred_pow_mul_pow hQ)
    (Nat.succ_pos _) h9
  obtain ⟨H₀, rfl, h10⟩ := NSAux32.NSRenameEqGt.rename_eq_gt_zero h6 x2
  refine hH ?_
  rw [eq_zero12 h6 h10 fun ω h => ?_, map_zero]
  have h2 := x3 (NSAux32.trans (intPt p K ω)) (NSAux32.struct_mulAdd_trans _) (NSAux32.struct_eq_gt_shift _) (by
    rw [trans_rename_eq_rename]
    exact memSupport_pow_mul_pow hθ (hω ω h))
  rw [NSAux32.constantCoeff_trans_eq, NSAux32.ev, aeval_rename] at h2
  simpa [Function.comp_def, intPt_coeff_zero_eq, aeval_eq_eval] using h2

end CoreLib.JetTheory.Jet.FactPrimeLtImp
