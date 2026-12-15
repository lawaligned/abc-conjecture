import Arithmetic.AuxPoly.WdegOneLe
import Arithmetic.CoreLib.JetTheory.MemWtLEDepIff

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly
open CoreLib.JetTheory.Jet

private theorem injective_oneDef_eq {d n : ℕ} (l : Fin d) : Function.Injective (oneDef (n := n) l) := by
  rintro ⟨⟨i, j⟩, hj⟩ ⟨⟨i', j'⟩, hj'⟩ h
  have h6 : j = j' := congrArg (fun v : VarT (constDep d n) => v.1.2) h
  subst h6
  have hii : i = i' := Subsingleton.elim _ _
  subst hii
  rfl

private theorem pdeg_mapDomain_eq_pdeg {d n : ℕ} (p : ℕ) (l l' : Fin d) (J : Mon (constDep 1 n)) :
    pdeg p (mapDomain (oneDef l) J) l' = if l' = l then pdeg p J 0 else 0 := by
  induction J using Finsupp.induction_linear with
  | zero => simp [pdeg]
  | add J J' tendstoAtTop hJ' =>
    rw [mapDomain_add]
    simp only [pdeg, map_add] at tendstoAtTop hJ' ⊢
    rw [tendstoAtTop, hJ']
    split_ifs <;> simp
  | single v k =>
    rw [mapDomain_single, pdeg, pdeg, Finsupp.weight_single, Finsupp.weight_single]
    have fn94 : v.1.1 = 0 := Subsingleton.elim _ _
    by_cases h : l' = l
    · simp [oneDef, h, fn94]
    · simp [oneDef, h, Ne.symm h]

private theorem pdeg_eq_zero2 {d n : ℕ} (p : ℕ) (l : Fin d) (b : Mon (constDep d n))
    (hb : ∀ v ∈ b.support, v.1.1 ≠ l) : pdeg p b l = 0 := by
  rw [pdeg, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v fn94 => by simp [hb v fn94]

private theorem wdeg_one_eq_sum_pdeg_mul_div {d n : ℕ} (p : ℕ) [Fact p.Prime] (a : Mon (constDep d n)) :
    wdeg p 1 a = ∑ l, (pdeg p a l : ℝ) * p / (p : ℝ) ^ n := by
  rw [wdeg_eq_sum_pdeg_div]
  simp

theorem factPrime121 : FactPrimeImpFactPrimeOneImp := by
  intro x2 g₁ d n M p _ hB K _ _ _ θ Q hθ hQ x3
  by_contra h6
  have h8 : ∀ (z : Fin d → ℤ) a, a ∈ (translate _ K (intPt p K z) Q).support → wdeg p 1 a ≤ M * θ := by
    intro z a ha
    obtain ⟨q, hq, hle, -⟩ := pdeg_pdeg_mem ha
    refine le_trans ?_ (mem_wtLE_dep_iff.1 hQ q hq)
    rw [wdeg_one_eq_sum_pdeg_mul_div, wdeg_one_eq_sum_pdeg_mul_div]
    gcongr with l
    exact_mod_cast hle l
  have h9 : ∀ (x y : Mon (constDep d n)) l, pdeg p (x + y) l = pdeg p x l + pdeg p y l := fun _ _ _ => map_add _ _ _
  have key : ∀ S : Finset (Fin d), ∃ z : Fin d → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ fn259 d n M) ∧
      (∀ i ∉ S, z i = 0) ∧ ∃ a ∈ (translate _ K (intPt p K z) Q).support,
        ∀ l ∈ S, (pdeg p a l : ℝ) * p / (p : ℝ) ^ n ≤ θ / d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨0, fun i => by simp, fun i _ => rfl, ?_⟩
      have h0 : intPt p K (0 : Fin d → ℤ) = 0 := funext fun l => by simp [intPt]
      rw [h0, translate_dep_zero_wittPt, AlgHom.id_apply]
      obtain ⟨a, ha⟩ := (MvPolynomial.ne_zero_iff).1 h6
      exact ⟨a, MvPolynomial.mem_support_iff.2 ha, by simp⟩
    | insert l S hl ih =>
      obtain ⟨z, h10, x4, a, ha, haS⟩ := ih
      have hd : (0 : ℝ) < d := by exact_mod_cast l.pos
      set P := translate _ K (intPt p K z) Q with hP
      set b : Mon (constDep d n) := a.filter (fun v => v.1.1 ≠ l) with hb
      set I : Mon (constDep 1 n) := a.comapDomain (oneDef l) (injective_oneDef_eq l).injOn with hI
      have hbl : ∀ v ∈ b.support, v.1.1 ≠ l := fun v fn94 => by
        rw [hb, Finsupp.support_filter] at fn94
        exact (Finset.mem_filter.1 fn94).2
      have hab : a = b + mapDomain (oneDef l) I := by
        ext v
        by_cases fn94 : v.1.1 = l
        · obtain ⟨w, rfl⟩ : v ∈ Set.range (oneDef l) :=
            ⟨⟨(0, v.1.2), v.2⟩, Subtype.ext (Prod.ext fn94.symm rfl)⟩
          rw [Finsupp.add_apply, hb, Finsupp.filter_apply_neg (fun v : VarT (constDep d n) => v.1.1 ≠ l) a (not_not.2 fn94),
            zero_add, mapDomain_apply_of_injective (injective_oneDef_eq l), hI, comapDomain_apply]
        · rw [Finsupp.add_apply, hb, Finsupp.filter_apply_pos (fun v : VarT (constDep d n) => v.1.1 ≠ l) a fn94,
            mapDomain_of_notMem_range _ _ ?_, add_zero]
          rintro ⟨w, hw⟩
          exact fn94 (congrArg (fun v : VarT (constDep d n) => v.1.1) hw).symm
      obtain ⟨c, hc, x5⟩ := x2 p K d n l b hbl
      have h11 : ∀ J : Mon (constDep 1 n), pdeg p (mapDomain (oneDef l) J) l = pdeg p J 0 := fun J => by
        rw [pdeg_mapDomain_eq_pdeg]
        simp
      have h14 : ∀ (J : Mon (constDep 1 n)) (l' : Fin d), l' ≠ l → pdeg p (mapDomain (oneDef l) J) l' = 0 :=
        fun J l' h => by
          rw [pdeg_mapDomain_eq_pdeg]
          simp [h]
      have h15 : c P ≠ 0 := by
        intro h
        refine (MvPolynomial.mem_support_iff.1 ha) ?_
        rw [hab, ← hc, h]
        simp
      have hcle : c P ∈ wtLE p _ K 1 (((d * M : ℕ) : ℝ) * (θ / d)) := by
        refine mem_wtLE_dep_iff.2 fun J tendstoAtTop => ?_
        have hJ' : b + mapDomain (oneDef l) J ∈ P.support := by
          rw [MvPolynomial.mem_support_iff, ← hc]
          exact MvPolynomial.mem_support_iff.1 tendstoAtTop
        have h1 := h8 z _ hJ'
        rw [wdeg_one_eq_sum_pdeg_mul_div] at h1
        rw [wdeg_one_eq_sum_pdeg_mul_div, Fin.sum_univ_one]
        have h2 := Finset.single_le_sum
          (f := fun l' => (pdeg p (b + mapDomain (oneDef l) J) l' : ℝ) * p / (p : ℝ) ^ n)
          (fun l' _ => by positivity) (Finset.mem_univ l)
        rw [h9, pdeg_eq_zero2 p l b hbl, h11, zero_add] at h2
        have e : ((d * M : ℕ) : ℝ) * (θ / d) = M * θ := by
          push_cast
          field_simp
        rw [e]
        exact h2.trans h1
      have hB₁ : fn259 1 n (d * M) = fn259 d n M := by
        simp only [fn259]
        ring_nf
      obtain ⟨ω, hω, hnot⟩ : ∃ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ fn259 1 n (d * M)) ∧
          c P ∉ vanishAt _ K (intPt p K ω) 1 (θ / d) := by
        by_contra h
        push Not at h
        exact h15 (g₁ n (d * M) p (hB₁ ▸ hB) K (θ / d) (c P) (div_pos hθ hd) hcle h)
      have h16 : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [h16, vanishAt, Submodule.mem_comap, AlgHom.toLinearMap_apply, mem_wtGT_dep_iff, ← x5] at hnot
      push Not at hnot
      obtain ⟨J, tendstoAtTop, h17⟩ := hnot
      refine ⟨z + Pi.single l (ω 0), fun i => ?_, fun i hi => ?_, b + mapDomain (oneDef l) J, ?_,
        fun l' hl' => ?_⟩
      · by_cases h18 : i = l
        · rw [h18, Pi.add_apply, Pi.single_eq_same, x4 l hl, zero_add, ← hB₁]
          exact hω 0
        · rw [Pi.add_apply, Pi.single_eq_of_ne h18, add_zero]
          exact h10 i
      · rw [Finset.mem_insert, not_or] at hi
        rw [Pi.add_apply, Pi.single_eq_of_ne hi.1, add_zero, x4 i hi.2]
      · have e : intPt p K (z + Pi.single l (ω 0)) = intPt p K (Pi.single l (ω 0)) + intPt p K z := by
          funext i
          simp [intPt, add_comm]
        rw [e, translate_dep_add_eq, ← hP, MvPolynomial.mem_support_iff, ← hc]
        exact MvPolynomial.mem_support_iff.1 tendstoAtTop
      · rw [h9]
        rcases Finset.mem_insert.1 hl' with h | h
        · rw [h, pdeg_eq_zero2 p l b hbl, zero_add, h11]
          rw [wdeg_one_eq_sum_pdeg_mul_div, Fin.sum_univ_one] at h17
          exact h17
        · have h19 : l' ≠ l := fun e => hl (e ▸ h)
          have e := congrArg (fun x => pdeg p x l') hab
          simp only [h9, h14 _ l' h19, add_zero] at e
          rw [h14 _ l' h19, add_zero, ← e]
          exact haS l' h
  obtain ⟨z, h10, -, a, ha, haS⟩ := key Finset.univ
  have h2 : θ < wdeg p 1 a := mem_wtGT_dep_iff.1 (x3 z h10) a ha
  rw [wdeg_one_eq_sum_pdeg_mul_div] at h2
  have h3 : ∑ l, (pdeg p a l : ℝ) * p / (p : ℝ) ^ n ≤ ∑ _l : Fin d, θ / d :=
    Finset.sum_le_sum fun l _ => haS l (Finset.mem_univ l)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp at h3
    linarith
  · rw [mul_div_cancel₀ _ (by positivity)] at h3
    linarith

end Arithmetic2.AuxPoly
