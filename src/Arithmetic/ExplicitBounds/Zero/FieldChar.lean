import Arithmetic.ExplicitBounds.NSFieldAlgebraMv.FieldRenameMapEq
import Arithmetic.ExplicitBounds.NSAlgOfSize.NatDegreeOptionEquivLeft

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open Arithmetic2 Arithmetic2.V MvPolynomial NumberField _root_.AbcStatement2 Arithmetic2.V.EffectiveForm
  NS393.NSFieldAlgebraMv NS393.NSFieldAlgebraMv.NSAddPowLe
open Fintype (card)

theorem fieldChar14 (sumMul : NSFieldAlgebraMv.FieldCharImpField) (relation : NSFieldAlgebraMv.FieldNumberFieldFintype2)
    (model : NSFieldAlgebraMv.FieldCharImpCommRing) :
    FieldCharImpFieldCharImpCommRing := by
  intro hlift x2 hcover a G G' x3 hquot x4 hgen hinv g s F γ ι Ψ _ _ _ _ _ c e ρ num den x
      hs hι x5 hρ
    het hx0 hnd
  obtain ⟨h6, h8⟩ := x3
  obtain ⟨K, _, _, x', z, hloc, hF, hx, x6, hind⟩ := sumMul hlift F γ ι s c e ρ x het
  have x7 := NSFieldAlgebraMv.NSAddPowLe.notMem_eq_gt_subst2 _ c ρ x' x6
  obtain ⟨γ', _, c', j, θ, W, B, A, h9, hθ, hW, hB, hA, x8, h10⟩ :=
    hgen g s F K γ ι c e ρ x' hι (by omega) hρ x7 hind
  dsimp only at h10
  obtain ⟨x9, x10, x11, hBA⟩ := h10
  have hxA : ∀ l, x' l ∈ z.A := fun l => (hx l).1
  have hvx : z.val ∘ x' = x := funext fun l => (hx l).2
  have h11 : z.val ∘ (x' ∘ e) = x ∘ e := funext fun i => (hx _).2
  have hspec : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, field3 (algebraMap F K ∘ c) x' P ∈ z.A ∧
      z.val (field3 (algebraMap F K ∘ c) x' P) = field3 c x P := by
    intro P
    have h := NSFieldAlgebraMv.NSAddPowLe.field_algebraMap_comp_mem_and_field_algebraMap z hF c x' hxA P
    rwa [hvx] at h
  have h14 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ,
      field3 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) =
          field3 (algebraMap F K ∘ c) x' P := by
    intro P
    rw [NSFieldAlgebraMv.NSAddPowLe.field_rename_map_eq, Function.comp_assoc, h9.1]
  have h15 : ∀ P : MvPolynomial (γ ⊕ ι) ℤ, field3 c x P ≠ 0 →
      field3 (algebraMap F K ∘ c') x' (rename (Sum.map j id) P) ≠ 0 := by
    intro P hP h0
    rw [h14] at h0
    apply hP
    rw [← (hspec P).2, h0, NSFieldAlgebraMv.NSAddPowLe.zero_eq_zero4]
  have h16 : ∀ l, x' l ≠ 0 :=
      fun l h0 => hx0 l (by rw [← (hx l).2, h0, NSFieldAlgebraMv.NSAddPowLe.zero_eq_zero4])
  set g₁ := G g + a + g with hg₁
  have x12 := NSFieldAlgebraMv.NSAddPowLe.le89 h6 g
  have h17 : g₁ ≤ G^[2] g := by
    have h := NSFieldAlgebraMv.NSAddPowLe.add_pow_le9 h6 (G g)
    have h2 : 2 ≤ a + G g + 2 := by omega
    have h3 : 2 * (a + G g + 2) ≤ (a + G g + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      exact Nat.mul_le_mul_right _ (le_trans h2 (Nat.le_mul_of_pos_right _ (by omega)))
    rw [show G^[2] g = G (G g) from rfl]
    omega
  have hcard : card γ' + card ι + card Ψ ≤ g₁ := by
    have := h9.2.1
    omega
  obtain ⟨Φ, _, 𝓜, h18, co, sym, h19, -, h20, x13, huniv⟩ :=
      model x2 hcover a G h6 hinv g₁ s F K γ' ι Ψ
    c' e x' θ W B A (fun f => rename (Sum.map j id) (num f))
        (fun f => rename (Sum.map j id) (den f)) hs hcard
    (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
        (by omega) hθ) (NSFieldAlgebraMv.NSAddPowLe.natDegree6 (by omega) hW)
            (NSFieldAlgebraMv.NSAddPowLe.natDegree6 (by omega) hB)
    (fun l => NSFieldAlgebraMv.NSAddPowLe.natDegree6 (by omega) (hA l)) x8 hind h16
    (fun f => ⟨NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 (by omega)
        (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (hnd f).1 _),
      NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4
          (by omega) (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_rename2 (hnd f).2.1 _),
              h15 _ (hnd f).2.2.1,
          h15 _ (hnd f).2.2.2⟩)
    x9 x10 x11 hBA
  set N := G^[4] g₁ with hN
  have h22 : N ≤ G^[6] g := by
    rw [hN, show G^[6] g = G^[4] (G^[2] g) from (Function.iterate_add_apply G 4 2 g)]
    exact NSFieldAlgebraMv.NSAddPowLe.pow_le_pow3 h6 le_rfl h17
  have EqOneAndEqOne : ∀ i ≤ 9, G^[i] g ≤ G' g := fun i hi =>
      (NSFieldAlgebraMv.NSAddPowLe.pow_le_pow3 h6 hi le_rfl).trans (h8 g)
  have h24 : G g ≤ N := by
    have h := NSFieldAlgebraMv.NSAddPowLe.pow_le_pow3 h6 (i := 1) (j := 4)
        (by norm_num) (show g ≤ g₁ by omega)
    rw [Function.iterate_one] at h
    exact h
  have h25 : G (G^[6] g) ≤ G' g := by
    rw [← Function.iterate_succ_apply' G 6 g]
    exact EqOneAndEqOne 7 (by omega)
  have hS : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg
      fun k _ => NSFieldAlgebraMv.NSAddPowLe.zero_le5 (c k)
  have hC : ∑ k, ht (c' k) ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) := by
    calc ∑ k, ht (c' k) ≤ ∑ _k : γ', (G g : ℝ) * (1 + ∑ k, ht (c k)) :=
          Finset.sum_le_sum fun k _ => h9.2.2 k
      _ = card γ' * ((G g : ℝ) * (1 + ∑ k, ht (c k))) := by simp [Finset.card_univ]
      _ ≤ (G g : ℝ) * (G g * (1 + ∑ k, ht (c k))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h9.2.1) (by positivity)
  by_cases h26 : field3 c' (x ∘ e) 𝓜.dl = 0
  · left
    have hsub : NSAlgOfSize.NSAndJumpOne.subst c' 𝓜.dl ≠ 0 := by
      intro h0
      apply h20.1.ne_zero
      rw [← NSFieldAlgebraMv.NSAddPowLe.aeval_subst_eq, h0, map_zero]
    have h27 : aeval (x ∘ e) (NSAlgOfSize.NSAndJumpOne.subst c' 𝓜.dl) = 0 := by
      rw [NSFieldAlgebraMv.NSAddPowLe.aeval_subst_eq_field]
      exact h26
    have hrel := relation N s F γ' c' 𝓜.dl (x ∘ e) h19.2.2.2.1 hsub h27
    have hM : (N + 1) * (1 + G g * G g) ≤ G' g :=
      (NSFieldAlgebraMv.NSAddPowLe.mul_one_add_mul h6 (by omega) (h24.trans h22)).trans h25
    refine NSFieldAlgebraMv.NSAddPowLe.existsMv4 hrel (h22.trans (EqOneAndEqOne 6 (by omega))) ?_
    have := NSFieldAlgebraMv.NSAddPowLe.mul_one_le_mul_one (Y := 0) hS le_rfl hC hM
    simpa using this
  have h28 : G g ≤ G' g := by
    have h := EqOneAndEqOne 1 (by omega)
    rwa [Function.iterate_one] at h
  by_cases h29 : ∃ h : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g h ∧ field3 c x h = 0 ∧
      field3 (algebraMap F K ∘ c) x' h ≠ 0
  · left
    obtain ⟨h, hh, oneAddListHeight2_2, hh'⟩ := h29
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨P, hP, hP0, h30⟩ := x4 g F K γ ι c (Finset.univ.map e) ρ h x'
        (by omega) hρ hh x7
    rw [NSFieldAlgebraMv.NSAddPowLe.aeval_subst_eq c x' h] at h30
    have hrel := NSFieldAlgebraMv.NSAddPowLe.existsMv_add_one_mul relation z hF e c P hP hP0 x' x hx
        (hspec h).1 hh'
      (by rw [(hspec h).2, oneAddListHeight2_2]) h30
    have h2 : G g + 1 ≤ G' g := le_trans
        (show G g + 1 ≤ G (G g) by have := NSFieldAlgebraMv.NSAddPowLe.le89 h6 (G g); omega)
      (EqOneAndEqOne 2 (by omega))
    refine NSFieldAlgebraMv.NSAddPowLe.existsMv4 hrel h28 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast h2)
        (by positivity))
  · right
    push Not at h29
    obtain ⟨x14, h33⟩ := NSFieldAlgebraMv.NSAddPowLe.field_algebraMap_comp_mem_and_field_algebraMap z hF c' (x' ∘ e)
        (fun i => hxA _) 𝓜.dl
    rw [h11] at h33
    obtain ⟨x15, h34⟩ := NSFieldAlgebraMv.NSAddPowLe.field_algebraMap_comp_mem_and_field_algebraMap z hF c' x' hxA θ
    rw [hvx] at h34
    have h35 : ∀ f, h18 f ∈ z.A ∧
        field3 c' (x ∘ e) 𝓜.dl * z.val (h18 f) = field8 c' (x ∘ e)
            (field3 c' x θ) (𝓜.el f) := by
      intro f
      obtain ⟨h36, h37⟩ := NSFieldAlgebraMv.NSAddPowLe.field_algebraMap_comp_mem z hF c' (x' ∘ e)
          (fun i => hxA _) x15 (𝓜.el f)
      rw [h11, h34] at h37
      have hinv : (field3 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ ∈ z.A :=
        hloc _ x14 (by rw [h33]; exact h26)
      have hmem : h18 f ∈ z.A := by
        have h := h20.2.2 f
        have hq : h18 f = (field3 (algebraMap F K ∘ c') (x' ∘ e) 𝓜.dl)⁻¹ *
            field8 (algebraMap F K ∘ c') (x' ∘ e) (field3 (algebraMap F K ∘ c')
                x' θ)
                (𝓜.el f) := by
          rw [← h, inv_mul_cancel_left₀ h20.1.ne_zero]
        rw [hq]
        exact z.A.mul_mem hinv h36
      refine ⟨hmem, ?_⟩
      rw [← h33, ← NSFieldAlgebraMv.NSAddPowLe.mul_eq_mul5 z x14 hmem, h20.2.2 f, h37]
    have hWx : field8 c' (x ∘ e) (field3 c' x θ) 𝓜.W = 0 := by
      obtain ⟨-, h38⟩ := NSFieldAlgebraMv.NSAddPowLe.field_algebraMap_comp_mem z hF c' (x' ∘ e)
          (fun i => hxA _) x15 𝓜.W
      rw [h11, h34, h20.2.1, NSFieldAlgebraMv.NSAddPowLe.zero_eq_zero4] at h38
      exact h38.symm
    refine ⟨γ', Φ, inferInstance, inferInstance, 𝓜, c', j, field3 c' x θ,
        fun f => z.val (h18 f),
      co, sym, ⟨h9.1, h9.2.1.trans h28, fun k => (h9.2.2 k).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast h28) (by positivity))⟩,
      NSFieldAlgebraMv.NSAddPowLe.andAnd3 (h22.trans (EqOneAndEqOne 6 (by omega))) h19,
          ⟨isUnit_iff_ne_zero.mpr h26, hWx, fun f => (h35 f).2⟩,
      ?_, ?_, ?_⟩
    · funext l
      simp only [Function.comp_apply]
      rw [show h18 (co l) = x' l from congrFun x13 l, (hx l).2]
    · intro f
      have hq := NSFieldAlgebraMv.NSAddPowLe.quotOfSize_add_one_pow c' x e θ (𝓜.el f) 𝓜.dl
          (NSAlgOfSize.NS17.MvPolynomialLeImp.bounded2_4 h24 hθ)
          (h19.2.2.2.2.2.1 f)
        h19.2.2.2.1 h26 (h35 f).2
      have h39 := hquot ((N + 1) ^ 2) F (γ' ⊕ ι) (Sum.elim c' x) _ hq
      rw [Fintype.sum_sum_type] at h39
      simp only [Sum.elim_inl, Sum.elim_inr] at h39
      have hsq : (N + 1) ^ 2 ≤ G N := by
        refine le_trans ?_ (NSFieldAlgebraMv.NSAddPowLe.add_pow_le9 h6 N)
        calc (N + 1) ^ 2 ≤ (a + N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ ≤ (a + N + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hY : G ((N + 1) ^ 2) ≤ G^[8] g := by
        have h := NSFieldAlgebraMv.NSAddPowLe.pow_le_pow3 h6 (i := 2) (j := 2) le_rfl h22
        rw [← Function.iterate_add_apply] at h
        exact le_trans (h6.1 hsq) h
      have h40 : G g ≤ G^[8] g := by
        have h := NSFieldAlgebraMv.NSAddPowLe.pow_le_pow3 h6 (i := 1) (j := 8)
            (by norm_num) (le_refl g)
        rwa [Function.iterate_one] at h
      have h41 : G (G^[8] g) ≤ G' g := by
        rw [← Function.iterate_succ_apply' G 8 g]
        exact h8 g
      have hM : G ((N + 1) ^ 2) * (1 + G g * G g) ≤ G' g :=
        (NSFieldAlgebraMv.NSAddPowLe.mul_one_add_mul h6 (by omega) h40).trans h41
      have hX : 0 ≤ ∑ l, ht (x l) := Finset.sum_nonneg
          fun l _ => NSFieldAlgebraMv.NSAddPowLe.zero_le5 _
      rw [← add_assoc] at h39
      exact h39.trans (NSFieldAlgebraMv.NSAddPowLe.mul_one_le_mul_one hS hX hC hM)
    · intro S _ c'' T Θ v' x16 x17
      obtain ⟨h1, h2, h3⟩ := huniv S c'' T Θ v' x16 x17
      refine ⟨h1, fun f => ?_, fun h hh oneAddListHeight2_2 => ?_⟩
      · simpa only [NSFieldAlgebraMv.NSAddPowLe.field_rename_map_eq] using h2 f
      · have h4 := h3 (rename (Sum.map j id) h) (by rw [h14]; exact h29 h hh oneAddListHeight2_2)
        rwa [NSFieldAlgebraMv.NSAddPowLe.field_rename_map_eq] at h4

end ExplicitBounds2.NS393.Zero4
