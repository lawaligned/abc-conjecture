import Arithmetic.ExplicitBounds.NSFactPrimeLt.FinEqTrueImpZero
import Arithmetic.CoreLib.JetTheory.OneVariableImp
import Arithmetic.ExplicitBounds.NSAux.AbsAtomDepMap

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds2.NSFactPrimeLt
open Arithmetic2
open CoreLib CoreLib.JetTheory.Jet MvPolynomial
open CoreLib.JetTheory (Term finrankSubFinrank)

variable [Pred13]

section Sec140
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem renameInl_eq_mem_wtLE_absInr_one_iff {Q : Alg (ModP.Fbar p) fun _ : ι => n} {x : ℝ} :
    NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n Q ∈ wtLE p (NSAux11.absInrInl ι κ φ n s)
        _ 1 x ↔ Q ∈ wtLE p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = NSAux11.absInrInl ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => mem_wtLE_dep_iff.2 fun a ha => ?_, fun hQ => NSEq30.rename_oneVariable_mem_wtLE h (ω := 1) hQ⟩
  have inj : Function.Injective (NSAux11.inlOneDefFactPrime (ι := ι) (κ := κ) (φ := φ) (s := s) n) :=
      fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : NSAux11.Struct16 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (NSAux11.inlOneDefFactPrime (κ := κ) (φ := φ) (s := s) n v).1.2 = (NSAux11.inlOneDefFactPrime (κ := κ)
        (φ := φ) (s :=
        s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := mem_wtLE_dep_iff.1 hQ (Finsupp.mapDomain (NSAux11.inlOneDefFactPrime n) a) (by
    rw [NSAux11.renameInlOneEq, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (NSEq30.wdeg_mapDomain_oneVariable_eq h 1 a).symm.trans_le this

private theorem indWt_filterEq_le_indWt {i j : Fin s} (h : j ≤ i) (l : NSAux11.Struct16 ι κ φ s) : indWt
    (NSAux11.filterEqGtAbsInr κ j) l ≤ indWt
    (NSAux11.filterEqGtAbsInr κ i) l := by
  have sub : l ∈ NSAux11.filterEqGtAbsInr (ι := ι) (φ := φ) κ j → l ∈ NSAux11.filterEqGtAbsInr (ι := ι)
      (φ := φ) κ i := by
    simp only [NSAux11.filterEqGtAbsInr, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold indWt
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

private theorem absAtom_absInr_eqInr_le {N : ℝ} {y : NSAux11.PointBounds ι s (NSAux11.cardFin ι n s k) →
    NSAux11.Struct16 ι κ φ s → ℤ}
    (x : ImpFinImpFinMul ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y (eqInrAbsZeroInl κ n x j)
        ≤ NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y
        (absZeroEqGtAtomInl κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [absZeroEqGtAtomInl, dif_pos j.2, NSAux11.absAtom_dep_eq_absAtom]
    exact le_sup_right
  | succ i _ ih =>
    rw [absZeroEqGtAtomInl]
    split_ifs
    · rw [NSAux11.absAtom_dep_eq_absAtom]
      exact le_sup_of_le_left ih
    · exact ih
end Sec140


theorem fintypeDecidable53 : FintypeDecidableImpFintypeCard := by
  intro h1f x2 x3 x4 x5 x6 ι κ φ _ _ _ n s k c1 c2 x7 falseTrueDef addMul2 h6 z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have x8 := h6.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := NSAux11.zero_lt_eqZero2 (s := s) hk
  have h8 : 3 ≤ NSAux11.eqZeroOneMul k s * N := h6.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have h9 : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : NSAux11.powAddDefEqZeroEq k = k * k + k := by rw [NSAux11.powAddDefEqZeroEq]; ring
  have h10 : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  obtain ⟨x9, h11⟩ := x3 ι κ φ n s k ρ u p falseTrueDef hρ hu
  obtain ⟨r, hr⟩ : ∃ r : WittPt p κ (Alg (ModP.Fbar p) fun _ : ι => n),
    r = fun c => aeval (genPt p (fun _ : ι => n) (ModP.Fbar p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → Alg (ModP.Fbar p) fun _ : ι => n,
    U = fun j f => inclOf p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := x4 h1f ι κ φ n s k c1 c2 x7 falseTrueDef addMul2 x8 z ρ u p N y' hρ hy
  have hπ := x5 h1f ι κ φ n s k c1 c2 x7 falseTrueDef addMul2 x8 z ρ u p N y' hu hy
  have hcp := x6 h1f ι κ φ n s k c1 c2 x7 falseTrueDef addMul2 x8 z ρ u p N y' hy
  have x10 := x2 ι κ φ n s k c1 c2 x7 falseTrueDef addMul2 x8 g τ γ x p N hA hN
  rw [← hr] at h11 hY ⊢
  rw [← hU]
  have hm : ∀ j, (NSAux11.eqZeroMulDef k s (j + 1) N : ℝ) ≤ NSAux11.eqZeroOneDivMul k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (NSAux11.zero_lt_eqZero_add hk j) h9).le
  have h14 : ∀ (j : ℕ) (P : Fin (NSAux11.eqZeroMulDef k s (j + 1) N) → Alg (ModP.Fbar p)
      fun _ : ι => n),
      (∀ a, P a ∈ NSAux11.wtLEOneWtLE p n k r τ γ U j) →
      ∏ a, NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a) ∈ wtLE p (NSAux11.absInrInl
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, renameInl_eq_mem_wtLE_absInr_one_iff]
    refine NSAux11.aux401 ?_ (NSAux11.pow_le_wtLE_dep (NSAux11.wtLE_le_wtLE_one j) _ (prod_mem_pow
        hP))
    have h1 := mul_le_mul_of_nonneg_right (NSAux11.powAdd_mul_eqZero_le (s := s) hk (j + 1))
        h9.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ NSAux11.powAddDefEqZeroEq k
            by linarith) (by linarith) (mul_pos (NSAux11.zero_lt_eqZero_add hk j) h9).le
    linarith
  have hI : relSpan p (ModP.Fbar p) n k r ≤ wtLE p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine mem17 (ev (ModP.Fbar p)
        (fun _ : κ => n) r) fun a ha => NSAux11.aux401 ?_
        (renameInl_eq_mem_wtLE_absInr_one_iff.1 (h11 a))
    exact mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 hB.2 a ha) (by linarith)
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (NSAux11.eqZeroMulDef k s (i + 1) N) → Alg (ModP.Fbar p) fun _ : ι => n, (∀ a,
          P a ∈ NSAux11.wtLEOneWtLE p n k r τ γ U i) →
      ∀ R : Alg (ModP.Fbar p) (NSAux11.absInrInl ι κ φ n s), R ∈ wtLE p _ _ (indWt
          (NSAux11.filterEqGtAbsInr κ i)) (NSAux11.oneAddMulSubMul k s
          (i + 1) * N) →
        R ∈ wtLE p _ _ 1 (NSAux11.eqZeroAddPowAdd k s (i + 1) * N) →
        (∏ a, NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ NSAux11.absAtomDepMap
            p (NSAux11.absInrInl ι κ φ n s) N y'
            (eqInrAbsZeroInl κ n x i) from
    fun i P hP R h1 h2 => NSAux11.mem_absAtom_dep_iff.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 x11
  subst hij
  have hs : 0 < s := i.pos
  have x12 := mul_le_mul_of_nonneg_right (NSAux11.eqZero_le_div hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      h9.le
  have x13 := mul_le_mul_of_nonneg_right (NSAux11.eqZero_le_div hk hs i.2.le) h9.le
  have hqm : NSAux11.powAddDefEqZeroEq k * NSAux11.eqZeroMulDef k s (i + 1) N + NSAux11.eqZeroAddPowAdd k s (i + 1)
      * N ≤ NSAux11.eqZeroAddPowAdd k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (NSAux11.zero_lt_powAdd hk).le
    rw [NSAux11.eqZero_eq_eqZero_add i.2]
    linarith
  have h15 : (∏ a, NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ TruncJets p
      (NSAux11.absInrInl ι κ φ n s)
      (ModP.Fbar p) N :=
    NSEq30.mem_wtLT_dep (mul_mem_wtLE_dep_add (h14 i P hP) x11) (by linarith)
  refine NSAux11.mem_absAtom_dep_foldrSup (NSAux11.mem_absAtom_dep_iff.2 ⟨h15, x10 i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  obtain ⟨pl, x14, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 x14
  obtain ⟨x15, x16⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have h16 : g i f ≤ k := x15 ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have h17 : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 x16
  have h18 : (g i f : ℝ) ≤ k := Nat.cast_le.2 h16
  show _ ∈ NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y' (((absZeroEqGtAtomInl κ n x i ⊓
      foldrSupAtomInrEqGt κ n i) ⊓ NSAux11.atomInlFilterEq κ n) ⊓
    .atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (NSAux11.def5 k s (i + 1) (x.2.2.1 i
        f) + NSAux11.eqZeroOneMul k s)))
  rw [NSAux11.absAtom_dep_eq_absAtom, NSAux11.absAtom_dep_eq_absAtom, NSAux11.absAtom_dep_eq_absAtom, x15]
  obtain ⟨Z₀, h19⟩ : ∃ Z₀, Z₀ = NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y'
      (absZeroEqGtAtomInl κ n x i) ⊔ NSAux11.absAtomDepMap p
      (NSAux11.absInrInl ι κ φ n s) N y' (foldrSupAtomInrEqGt κ n i) ⊔
    NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y' (NSAux11.atomInlFilterEq κ n) ⊔
        NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (NSAux11.def5 k s (i + 1) (g i f) +
          NSAux11.eqZeroOneMul k s))) := ⟨_,
          rfl⟩
  have h20 : NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y' (absZeroEqGtAtomInl κ n x i) ≤ Z₀ :=
    h19 ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have h22 : NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y' (foldrSupAtomInrEqGt κ n i) ≤ Z₀ := h19 ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have h24 : NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y' (NSAux11.atomInlFilterEq κ n) ≤
      Z₀ := h19 ▸ le_sup_of_le_left le_sup_right
  have a4 : NSAux11.absAtomDepMap p (NSAux11.absInrInl ι κ φ n s) N y'
      (.atom (.t (.inl ()) {.inr (.inr (.inl (i, f)))} (NSAux11.def5 k s (i + 1)
          (g i f) + NSAux11.eqZeroOneMul k s))) ≤ Z₀ := h19 ▸ le_sup_right
  rw [← h19]
  obtain ⟨Z, eqGt5⟩ : ∃ Z : Submodule (ModP.Fbar p) (Alg (ModP.Fbar p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (NSAux11.renameInlOneEq (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← eqGt5]
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * NSAux11.eqZeroOneMul k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, NSAux11.eqZeroMulDef k s (a + 1) N := ⟨_, rfl⟩
  have mulPowLe2 : 3 * NSAux11.eqZeroOneMul k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have mulPow2 : (b : ℝ) ≤ 3 * NSAux11.eqZeroOneMul k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * NSAux11.eqZeroOneMul k s * N by positivity)]
  have h25 : (c : ℝ) ≤ 1 + 2 * NSAux11.eqZeroOneDivMul k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (NSAux11.sum_mem_range_eqZero hk i.2.le) h9.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : NSAux11.eqZeroOneDivMul k s (i + 1) * N < NSAux11.eqZeroMulDef k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := NSAux11.mul_eqZero_le_eqZero_add_one hk i.2
  have s2 := NSAux11.mul_eqZero_le_eqZero hk i.2
  have x17 := mul_le_mul_of_nonneg_right s1 h9.le
  have x18 := mul_le_mul_of_nonneg_right s2 h9.le
  obtain ⟨E, hE⟩ : ∃ E, NSAux11.eqZeroMulDef k s (i + 1) N = E + b + c := by
    have : b + c ≤ NSAux11.eqZeroMulDef k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ NSAux11.eqZeroMulDef k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨NSAux11.eqZeroMulDef k s (i + 1) N - (b + c), by omega⟩
  have h26 : (NSAux11.eqZeroMulDef k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have h27 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have inlAbbrevFinPow : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [h26, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ relSpan p _ n k r ⊔ null p _ n k r τ γ U i) * wtLE p _ _ 1 k) ^
      NSAux11.eqZeroMulDef k s (i + 1) N ≤ Z := by
    rw [hE]
    refine NSAux11.s''_mul_wtLE_dep (y := k * k) ?_ hI ((NSAux11.null_le_wtLE_one i).trans
        (NSAux11.aux401 h10)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact NSAux11.aux401 (mul_le_mul_of_nonneg_right h18
          (by linarith)) (pow_mem_wtLE_dep (renameInl_eq_mem_wtLE_absInr_one_iff.1 (x9 i i.2 f)) _)
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((eqGt5 _).2 ?_)
      have hg : NSAux11.def5 k s (i + 1) (g i f) = g i f * (NSAux11.eqZeroOneDivMul k s
          (i + 1) - 2 * NSAux11.eqZeroOneDivMul k s i - 4 * NSAux11.eqZeroOneMul k s) - 4 *
              NSAux11.eqZeroOneMul k s := by
        rw [NSAux11.def5, NSAux11.mulEqZeroSub, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ NSAux11.eqZeroOneDivMul k s
            (i + 1) - 2 * NSAux11.eqZeroOneDivMul k s i - 4 * NSAux11.eqZeroOneMul k s by linarith) h17
        linarith
      have := NSAux11.mem_absAtom_dep_iff.2 (hπ i f (NSAux11.def5 k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (NSAux11.eqZeroOneDivMul k s (i + 1) - 2 * NSAux11.eqZeroOneDivMul k s i - 4 *
            NSAux11.eqZeroOneMul k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (mul_mem_wtLE_dep_add (renameInl_eq_mem_wtLE_absInr_one_iff.2 hC) x11) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h18 h27)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [NSAux11.absAtom_dep_eq_absAtom] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le h22 a4 this
    · rw [relSpan, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine mem17 (ev (ModP.Fbar p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (eqGt5 _).2 ?_
      have h1 := mem_wtGE_dep_iff.1 (NSAux11.pow_le_wtGE_dep inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_wtLE_dep_iff.1 (NSAux11.pow_le_wtLE_dep inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := NSAux11.mem_absAtom_dep_iff.2 (hY i a _ _
          (by linarith) (mul_mem_wtLE_dep_add (renameInl_eq_mem_wtLE_absInr_one_iff.2 hC) x11) (by push_cast; linarith))
      rw [NSAux11.absAtom_dep_eq_absAtom] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le h22 h24 this
    · rw [hc]
      refine NSAux11.null_pow_one_add
          (fun a => NSAux11.eqZeroMulDef k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine pow_le (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (eqGt5 _).2 ?_) ha
      have hC' : C ∈ wtLE p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine NSAux11.aux401 ?_ hC
        have := mul_le_mul_of_nonneg_left h10 c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (mul_mem_wtLE_dep_add (h14 j P' hP') x11) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (NSAux11.renameInlOneEq p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J tendstoAtTop => ?_)).1 (h22 (NSAux11.mem_absAtom_dep_iff.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      refine h20 (absAtom_absInr_eqInr_le x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ wtLE p _ _ (indWt (NSAux11.filterEqGtAbsInr κ (⟨j, hjs⟩ : Fin s))) (NSAux11.oneAddMulSubMul
          k s (i + 1) * N) :=
          mem_wtLE_dep_iff.2 fun a ha =>
          (wdeg_le_wdeg2 (indWt_filterEq_le_indWt (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_wtLE_dep_iff.1 hR1 a ha)
        refine NSAux11.aux401 ?_ (mul_mem_wtLE_dep_add ((hS J tendstoAtTop).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (NSAux11.oneAdd_add_mul_eqZero hk (show j + 1 < i + 1
            by omega) i.2) h9.le
        show _ ≤ NSAux11.oneAddMulSubMul k s (j + 1) * N
        linarith
      · refine NSAux11.aux401 ?_ (mul_mem_wtLE_dep_add (hS J tendstoAtTop).2.1 x11)
        have := mul_le_mul_of_nonneg_right (NSAux11.eqZero_le_eqZero hk (show j + 1 ≤ i from hj)
            i.2.le) h9.le
        show _ ≤ NSAux11.eqZeroAddPowAdd k s (j + 1) * N
        linarith
  exact hle (prod_mem_pow fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

end ExplicitBounds2.NSFactPrimeLt
