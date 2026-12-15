module

public import Mathlib

@[expose] public section

open Finset
namespace CoreLib.NSAntiAntitoneTop

variable {L : Type*} [Lattice L] [OrderBot L]

def eqOne3 (S S' : ℕ → L) (i : ℕ) : L := (range (i + 1)).sup fun j => S j ⊓ S' (i - j)

section Out
variable {S S' : ℕ → L} {i : ℕ} {t : L}

theorem le108 {j j' : ℕ} (h : j + j' = i) : S j ⊓ S' j' ≤ eqOne3 S S' i := by
  obtain rfl : j' = i - j := by omega
  exact le_sup (f := fun j => S j ⊓ S' (i - j)) (mem_range.2 (by omega))

theorem eqOne_le2 (h : ∀ j j', j + j' = i → S j ⊓ S' j' ≤ t) : eqOne3 S S' i ≤ t :=
  Finset.sup_le fun j hj => h j _ (by have := mem_range.1 hj; omega)

theorem eqOne_zero_eq_zero : eqOne3 S S' 0 = S 0 ⊓ S' 0 := by simp [eqOne3]

theorem eqOne_le (hS : Antitone S) (hS' : Antitone S') {j j' : ℕ} (h : j + j' = i + 1) :
    eqOne3 S S' i ≤ S j ⊔ S' j' :=
  eqOne_le2 fun k k' hk => by
    rcases le_or_gt j k with hj | hj
    · exact le_sup_of_le_left (inf_le_of_left_le (hS hj))
    · exact le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))

theorem eqOne_le_zero2 (hS : Antitone S) : eqOne3 S S' i ≤ S 0 :=
  eqOne_le2 fun j _ _ => inf_le_of_left_le (hS j.zero_le)

theorem eqOne_le_zero (hS' : Antitone S') : eqOne3 S S' i ≤ S' 0 :=
  eqOne_le2 fun _ j' _ => inf_le_of_right_le (hS' j'.zero_le)

theorem le_eqOne [IsModularLattice L] (hS : Antitone S) (hS' : Antitone S') (h₀ : t ≤ S 0) (h₀' : t ≤ S' 0)
    (h : ∀ j j', j + j' + 1 = i → t ≤ S (j + 1) ⊔ S' (j' + 1)) : t ≤ eqOne3 S S' i := by
  induction i generalizing S t with
  | zero => exact eqOne_zero_eq_zero (S := S) (S' := S') ▸ le_inf h₀ h₀'
  | succ i ih =>
    set c := S 0 ⊓ S' (i + 1) with hc
    have h6 : (t ⊔ c) ⊓ S 1 ≤ eqOne3 (fun j => S (j + 1)) S' i := by
      refine ih (fun a b hab => hS (Nat.succ_le_succ hab)) inf_le_right
        (inf_le_of_left_le (sup_le h₀' (inf_le_of_right_le (hS' (Nat.zero_le _))))) fun j j' hj => ?_
      exact inf_le_of_left_le (sup_le (h (j + 1) j' (by omega))
        (le_sup_of_le_right (inf_le_of_right_le (hS' (by omega)))))
    have ht : t ≤ S 1 ⊔ c := by
      rw [hc, inf_comm, ← sup_inf_assoc_of_le _ (hS (Nat.zero_le 1))]
      exact le_inf (h 0 i (by omega)) h₀
    calc t ≤ (c ⊔ S 1) ⊓ (t ⊔ c) := le_inf (sup_comm (S 1) c ▸ ht) le_sup_left
      _ = c ⊔ S 1 ⊓ (t ⊔ c) := sup_inf_assoc_of_le _ le_sup_right
      _ ≤ eqOne3 S S' (i + 1) := sup_le (le108 (by omega)) <| (inf_comm _ _).le.trans <| h6.trans <|
          eqOne_le2 fun j j' hj => le108 (S := S) (by omega)

theorem eqOne_eq_bot {m : ℕ} (hb : ∀ j, m < j → S j = ⊥ ∧ S' j = ⊥) (hi : 2 * m < i) : eqOne3 S S' i = ⊥ :=
  le_bot_iff.1 <| eqOne_le2 fun j j' hj => by
    rcases lt_or_ge m j with h | h
    · exact inf_le_of_left_le (hb j h).1.le
    · exact inf_le_of_right_le (hb j' (by omega)).2.le

theorem eqOne5 {P : L → Prop} (hbot : P ⊥) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b)) (i : ℕ) : P (eqOne3 S S' i) :=
  sup_induction hbot (fun a ha b hb => hsup a b ha hb) fun j _ => hinf _ _ (hP j).1 (hP _).2
end Out

def mulSubOneDefImp (S : ℕ → L) (j : ℕ) : L := S (2 * j - 1)
def mulSectionVariableImpAntitone (S : ℕ → L) (j : ℕ) : L := S (2 * j)

section Sec119
variable {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
include hS

omit [OrderBot L] in
theorem antitone_mulSub : Antitone (mulSubOneDefImp S) := fun _ _ h => hS (by omega)
omit [OrderBot L] in
theorem antitone_mulSection : Antitone (mulSectionVariableImpAntitone S) := fun _ _ h => hS (by omega)

include hS'

omit hS hS' in
theorem eqOne_mulSub_one_eq : eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') 1 = eqOne3 S S' 1 := by
  simp [eqOne3, mulSubOneDefImp, range_add_one]

theorem eqOne_mulSub_add_one (i : ℕ) :
    eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1) ⊔ eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') i = eqOne3 S S' (2 * i) := by
  refine le_antisymm (sup_le (eqOne_le2 fun j j' h => ?_)
    (eqOne_le2 fun j j' h => le108 (j := 2 * j) (j' := 2 * j') (by omega))) (eqOne_le2 fun k k' h => ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine le_trans ?_ (le108 (j := 0) (j' := 2 * i) (by omega))
      exact inf_le_inf le_rfl (hS' (by omega))
    rcases Nat.eq_zero_or_pos j' with rfl | hj'
    · refine le_trans ?_ (le108 (j := 2 * i) (j' := 0) (by omega))
      exact inf_le_inf (hS (by omega)) le_rfl
    exact le108 (j := 2 * j - 1) (j' := 2 * j' - 1) (by omega)
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · obtain rfl : k' = 2 * (i - j) := by omega
      exact le_sup_of_le_right (le108 (S := mulSectionVariableImpAntitone S) (S' := mulSectionVariableImpAntitone S') (by omega))
    · refine le_sup_of_le_left (le_trans ?_ (le108 (j := j + 1) (j' := i - j) (by omega)))
      exact inf_le_inf (hS (by omega)) (hS' (by omega))

theorem eqOne_mulSub_add_one_eqOne_mulSection_eq [IsModularLattice L] (i : ℕ) :
    eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1) ⊓ eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') i = eqOne3 S S' (2 * i + 1) := by
  refine le_antisymm (le_eqOne hS hS' ?_ ?_ fun k k' h => ?_) (eqOne_le2 fun k k' h => le_inf ?_ ?_)
  · exact inf_le_of_right_le (eqOne_le_zero2 (antitone_mulSection hS))
  · exact inf_le_of_right_le (eqOne_le_zero (antitone_mulSection hS'))
  · rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · refine inf_le_of_left_le ((eqOne_le (antitone_mulSub hS) (antitone_mulSub hS') (j := j + 1) (j' := i + 1 - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
    · refine inf_le_of_right_le ((eqOne_le (antitone_mulSection hS) (antitone_mulSection hS') (j := j + 1) (j' := i - j)
        (by omega)).trans (sup_le_sup (hS (by omega)) (hS' (by omega))))
  · refine le_trans ?_ (le108 (j := (k + 1) / 2) (j' := (k' + 1) / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
  · refine le_trans ?_ (le108 (j := k / 2) (j' := k' / 2) (by omega))
    exact inf_le_inf (hS (by omega)) (hS' (by omega))
end Sec119

theorem sum_mem_range_mul_eq_sum_mem (f : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ range (2 * m), f j = ∑ j ∈ range m, f (2 * j) + ∑ j ∈ range m, f (2 * j + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring

theorem sum_mem_range_add_one_eqOne_mulSub [IsModularLattice L] {S S' : ℕ → L} (hS : Antitone S) (hS' : Antitone S')
    (m : ℕ) (hb : eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (m + 2) = ⊥) (χ : L → ℝ) (e : ℝ)
    (hχ : ∀ i, χ (eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1)) + χ (eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') i) - e ≤
      χ (eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1) ⊔ eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') i) +
        χ (eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1) ⊓ eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') i)) :
    ∑ i ∈ range (m + 1), χ (eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1)) +
        ∑ i ∈ range (m + 1), χ (eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') (i + 1)) - m * e ≤
      ∑ i ∈ range (2 * (m + 1)), χ (eqOne3 S S' (i + 1)) := by
  have hlast : eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') (m + 1) = eqOne3 S S' (2 * m + 1 + 1) := by
    rw [← bot_sup_eq (eqOne3 (mulSectionVariableImpAntitone S) _ _), ← hb, eqOne_mulSub_add_one hS hS']; rfl
  have hmid : ∑ i ∈ range m, (χ (eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1 + 1)) + χ (eqOne3 (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') (i + 1)) - e) ≤
      ∑ i ∈ range m, (χ (eqOne3 S S' (2 * i + 1 + 1)) + χ (eqOne3 S S' (2 * (i + 1) + 1))) :=
    sum_le_sum fun i _ => by
      have := hχ (i + 1)
      rwa [eqOne_mulSub_add_one hS hS', eqOne_mulSub_add_one_eqOne_mulSection_eq hS hS'] at this
  rw [sum_mem_range_mul_eq_sum_mem, sum_range_succ' (fun i => χ (eqOne3 (mulSubOneDefImp S) (mulSubOneDefImp S') (i + 1))),
    sum_range_succ' (fun i => χ (eqOne3 S S' (2 * i + 1))), sum_range_succ, sum_range_succ, hlast, zero_add,
    eqOne_mulSub_one_eq]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hmid
  simp only [mul_zero, zero_add]
  linarith

theorem sum_mem_range_pow_add_one_add [IsModularLattice L] (q : ℕ) (S S' : ℕ → L) (hS : Antitone S) (hS' : Antitone S')
    (h0 : S 0 = S' 0) (hb : ∀ j, 2 ^ q < j → S j = ⊥ ∧ S' j = ⊥)
    (P : L → Prop) (hP : ∀ j, P (S j) ∧ P (S' j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ j ∈ range (2 ^ q), (χ (S (j + 1)) + χ (S' (j + 1))) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ range (2 ^ (q + 1)), χ (eqOne3 S S' (i + 1)) := by
  have hbot : P ⊥ := (hb (2 ^ q + 1) (Nat.lt_succ_self _)).1 ▸ (hP _).1
  have he : 0 ≤ e := by
    have := hχ ⊥ ⊥ hbot hbot
    rw [sup_idem, inf_idem] at this
    linarith
  induction q generalizing S S' with
  | zero =>
    have h₁ : eqOne3 S S' 1 = S 1 ⊔ S' 1 := by
      refine le_antisymm (eqOne_le hS hS' rfl) (sup_le ?_ ?_)
      · exact (le_inf le_rfl ((hS zero_le_one).trans h0.le)).trans (le108 (j := 1) (j' := 0) rfl)
      · exact (le_inf ((hS' zero_le_one).trans h0.ge) le_rfl).trans (le108 (j := 0) (j' := 1) rfl)
    have h₂ : eqOne3 S S' 2 = S 1 ⊓ S' 1 := by
      simp [eqOne3, range_add_one, (hb 2 (by norm_num)).1, (hb 2 (by norm_num)).2]
    simpa [sum_range_succ, h₁, h₂] using hχ _ _ (hP 1).1 (hP 1).2
  | succ q ih =>
    have hbo : ∀ j, 2 ^ q < j → mulSubOneDefImp S j = ⊥ ∧ mulSubOneDefImp S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have hbe : ∀ j, 2 ^ q < j → mulSectionVariableImpAntitone S j = ⊥ ∧ mulSectionVariableImpAntitone S' j = ⊥ := fun j hj => hb _ (by rw [pow_succ]; omega)
    have h6 : ∀ j, P (mulSubOneDefImp S j) ∧ P (mulSubOneDefImp S' j) := fun j => hP _
    have hPe : ∀ j, P (mulSectionVariableImpAntitone S j) ∧ P (mulSectionVariableImpAntitone S' j) := fun j => hP _
    have ho := ih (mulSubOneDefImp S) (mulSubOneDefImp S') (antitone_mulSub hS) (antitone_mulSub hS') h0 hbo h6
    have x2 := ih (mulSectionVariableImpAntitone S) (mulSectionVariableImpAntitone S') (antitone_mulSection hS) (antitone_mulSection hS') h0 hbe hPe
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ (q + 1) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by positivity)).symm⟩
    have h8 := sum_mem_range_add_one_eqOne_mulSub hS hS' m (eqOne_eq_bot hbo (by rw [pow_succ] at hm; omega)) χ e fun i =>
      hχ _ _ (eqOne5 hbot h6 hsup hinf _) (eqOne5 hbot hPe hsup hinf _)
    have hm' : (m : ℝ) + 1 = 2 * 2 ^ q := by rw [← pow_succ']; exact_mod_cast hm.symm
    rw [← hm, ← pow_succ'] at h8
    have h9 : ∑ j ∈ range (2 ^ (q + 1)), (χ (S (j + 1)) + χ (S' (j + 1))) =
        ∑ j ∈ range (2 ^ q), (χ (mulSubOneDefImp S (j + 1)) + χ (mulSubOneDefImp S' (j + 1))) +
          ∑ j ∈ range (2 ^ q), (χ (mulSectionVariableImpAntitone S (j + 1)) + χ (mulSectionVariableImpAntitone S' (j + 1))) := by
      rw [pow_succ', sum_mem_range_mul_eq_sum_mem]; rfl
    rw [h9]
    push_cast
    have : (2 : ℝ) ^ (q + 1) * (q + 1 + 1) * e = 2 * (2 ^ q * (q + 1) * e) + m * e + e := by
      rw [pow_succ']; linear_combination (-e) * hm'
    linarith

def conv (r : ℕ) (Y Z : ℤ → L) (i : ℤ) : L := (Icc (-(r : ℤ)) r).sup fun j => Y j ⊓ Z (i - j)

structure AntiAntitoneTop (r : ℕ) (Y : ℤ → L) : Prop where
  anti : Antitone Y
  top : ∀ j, Y j ≤ Y (-r)
  bot : ∀ j, (r : ℤ) < j → Y j = ⊥

section Int
variable {r : ℕ} {Y Z : ℤ → L} (hY : AntiAntitoneTop r Y) (eqGt5 : AntiAntitoneTop r Z)

include hY in
theorem sub_le_conv (eqGt5 : Antitone Z) (i j : ℤ) : Y j ⊓ Z (i - j) ≤ conv r Y Z i := by
  rcases lt_or_ge (r : ℤ) j with h | h
  · exact inf_le_of_left_le ((hY.bot j h).le.trans bot_le)
  rcases le_total (-(r : ℤ)) j with h' | h'
  · exact le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨h', h⟩)
  · exact le_trans (inf_le_inf (hY.top j) (eqGt5 (by omega)))
      (le_sup (f := fun j => Y j ⊓ Z (i - j)) (mem_Icc.2 ⟨le_rfl, by omega⟩))

include eqGt5 in
theorem conv_eq_bot {i : ℤ} (hi : 2 * (r : ℤ) < i) : conv r Y Z i = ⊥ :=
  le_bot_iff.1 <| Finset.sup_le fun j hj =>
    inf_le_of_right_le (eqGt5.bot _ (by have := (mem_Icc.1 hj).2; omega)).le

include hY eqGt5 in
theorem eqOne_eq_gt_sub (i : ℕ) : eqOne3 (fun j => Y (j - r)) (fun j => Z (j - r)) i = conv r Y Z (i - 2 * r) := by
  refine le_antisymm (eqOne_le2 fun j j' h => ?_) (Finset.sup_le fun j hj => ?_)
  · exact le_trans (inf_le_inf le_rfl (eqGt5.anti (by omega))) (sub_le_conv hY eqGt5.anti _ (j - r))
  · have hj := mem_Icc.1 hj
    rcases le_total (j + r) i with h | h
    · refine le_trans ?_ (le108 (j := (j + r).toNat) (j' := (i - (j + r)).toNat) (by omega))
      exact inf_le_inf (hY.anti (by omega)) (eqGt5.anti (by omega))
    · refine le_trans ?_ (le108 (j := i) (j' := 0) rfl)
      exact inf_le_inf (hY.anti (by omega)) (by simpa using eqGt5.top _)

theorem sum_mem_range_add (f : ℤ → ℝ) {r n : ℕ} (hn : 2 * r ≤ n) (hf : ∀ j, (r : ℤ) < j → f j = 0) :
    ∑ j ∈ range n, f ((j + 1 : ℕ) - r) = ∑ i ∈ Ioc (-(r : ℤ)) r, f i := by
  rw [← sum_subset (range_mono hn) fun j _ hj => hf _ (by rw [mem_range] at hj; omega)]
  refine sum_bij (fun j _ => ((j + 1 : ℕ) : ℤ) - r) (fun j hj => ?_) (fun j _ k _ h => by omega) (fun i hi => ?_)
    fun _ _ => rfl
  · rw [mem_range] at hj
    rw [mem_Ioc]
    omega
  · rw [mem_Ioc] at hi
    exact ⟨(i + r - 1).toNat, mem_range.2 (by omega), by omega⟩

include hY eqGt5 in
theorem sum_mem_ioc_sub_add_sub_pow [IsModularLattice L] {q : ℕ} (hq : 2 * r ≤ 2 ^ q) (h0 : Y (-r) = Z (-r))
    (P : L → Prop) (hP : ∀ j, P (Y j) ∧ P (Z j))
    (hsup : ∀ a b, P a → P b → P (a ⊔ b)) (hinf : ∀ a b, P a → P b → P (a ⊓ b))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (e : ℝ) (hχ : ∀ a b, P a → P b → χ a + χ b - e ≤ χ (a ⊔ b) + χ (a ⊓ b)) :
    ∑ i ∈ Ioc (-(r : ℤ)) r, (χ (Y i) + χ (Z i)) - 2 ^ q * (q + 1) * e ≤
      ∑ i ∈ Ioc (-(2 * r : ℤ)) (2 * r), χ (conv r Y Z i) := by
  have h := sum_mem_range_pow_add_one_add q (fun j => Y (j - r)) (fun j => Z (j - r)) (fun a b h => hY.anti (by omega))
    (fun a b h => eqGt5.anti (by omega)) (by simpa using h0)
    (fun j hj => ⟨hY.bot _ (by omega), eqGt5.bot _ (by omega)⟩) P (fun j => hP _) hsup hinf χ e hχ
  simp only [eqOne_eq_gt_sub hY eqGt5] at h
  rw [sum_mem_range_add (fun i => χ (Y i) + χ (Z i)) hq fun j hj => by simp [hY.bot j hj, eqGt5.bot j hj, h₀]] at h
  have h' := sum_mem_range_add (fun i => χ (conv r Y Z i)) (r := 2 * r) (n := 2 ^ (q + 1))
    (by rw [pow_succ]; omega) fun j hj => by rw [conv_eq_bot eqGt5 (by omega), h₀]
  push_cast at h h'
  rwa [h'] at h
end Int

end CoreLib.NSAntiAntitoneTop
