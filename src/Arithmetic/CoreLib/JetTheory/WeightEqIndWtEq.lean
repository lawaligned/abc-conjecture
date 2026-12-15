module
public import Arithmetic.CoreLib.JetTheory.WeightEqGt
public import Arithmetic.CoreLib.JetTheory.ProdMemCoeffSub

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSDepLeMem

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem zero_lt13 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem one_lt2 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem weight_eq_sum2 (w : VarT dep → ℝ) (s : Mon dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weightEq_add_eq_weightEq (ω : ι → ℝ) (s s' : Mon dep) : weightEqGt p ω (s + s') = weightEqGt p ω s + weightEqGt p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem affineHeight2_add_eq_affineHeight2 (s s' : Mon dep) : affineHeight2 p (s + s') = affineHeight2 p s + affineHeight2 p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weightEq_single_eq_mul (ω : ι → ℝ) (β : VarT dep) (e : ℕ) :
    weightEqGt p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [weightEqGt, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem indWt_eq_one_zero (l l' : ι) : indWt {l} l' = if l' = l then 1 else 0 := by simp [indWt]

omit [Fact p.Prime] [Fintype ι] in
theorem zero_le_indWt (l l' : ι) : 0 ≤ indWt {l} l' := by
  rw [indWt_eq_one_zero]
  split_ifs <;> norm_num

theorem one_div_pow_one {s : Mon dep} {β : VarT dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ weightEqGt p (indWt {β.1.1}) s := by
  have hp := zero_lt13 (p := p)
  rw [weightEqGt, weight_eq_sum2]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : VarT dep => s γ * (indWt {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (zero_le_indWt _ _) (by positivity))) (Finset.mem_univ β))
  rw [indWt_eq_one_zero, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def WeightEqIndWtEq (u : ι → ℕ) (s : Mon dep) : Prop := ∀ l, weightEqGt p (indWt {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def WeightEqAndLe (u : ι → ℕ) (s : Mon dep) : Prop := WeightEqIndWtEq p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem zeroAdd_weightEq_dep_eq_dep : ZeroAddImp (WeightEqIndWtEq p (dep := dep)) where
  zero l := by simp [weightEqGt]
  add u u' s s' h h' l := by
    rw [weightEq_add_eq_weightEq, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem WeightEqIndWtEq.one_le_degree {u : ι → ℕ} {s : Mon dep} (h : WeightEqIndWtEq p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := zero_lt13 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [weightEqGt] at h1

omit [Fintype ι] in
theorem weightEq_add (u u' : ι → ℕ) (s s' : Mon dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : WeightEqIndWtEq p u s) (h' : WeightEqIndWtEq p u' s') :
    WeightEqAndLe p (u + u') (s + s') :=
  ⟨zeroAdd_weightEq_dep_eq_dep.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.one_le_degree hu) (h'.one_le_degree hu')⟩

omit [Fintype ι] in
theorem weightEq_single_one_pow (β : VarT dep) {k : ℕ} (hk : k ≤ β.1.2) :
    WeightEqIndWtEq p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := zero_lt13 (p := p)
  intro l
  rw [weightEq_single_eq_mul, indWt_eq_one_zero]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def WeightEqIndWtEq2 (a s : Mon dep) : Prop := (∀ l, weightEqGt p (indWt {l}) s = weightEqGt p (indWt {l}) a) ∧ affineHeight2 p a ≤ affineHeight2 p s

variable (p) in
def WeightEqIndWtEqWeightEqIndWt (a s : Mon dep) : Prop := (∀ l, weightEqGt p (indWt {l}) s = weightEqGt p (indWt {l}) a) ∧ affineHeight2 p a < affineHeight2 p s

omit [Fact p.Prime] [Fintype ι] in
theorem zeroAdd_weightEq_dep_eq : ZeroAddImp (WeightEqIndWtEq2 p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [weightEq_add_eq_weightEq, weightEq_add_eq_weightEq, h.1, h'.1], by
    rw [affineHeight2_add_eq_affineHeight2, affineHeight2_add_eq_affineHeight2]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem weightEq_add2 (a b s s' : Mon dep) (h : WeightEqIndWtEqWeightEqIndWt p a s) (h' : WeightEqIndWtEq2 p b s') : WeightEqIndWtEqWeightEqIndWt p (a + b) (s + s') :=
  ⟨fun l => by rw [weightEq_add_eq_weightEq, weightEq_add_eq_weightEq, h.1, h'.1], by
    rw [affineHeight2_add_eq_affineHeight2, affineHeight2_add_eq_affineHeight2]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem WeightEqAndLe.weightEq_single_one {β : VarT dep} {s : Mon dep} (h : WeightEqAndLe p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    WeightEqIndWtEqWeightEqIndWt p (Finsupp.single β 1) s := by
  have hp := zero_lt13 (p := p)
  have h6 : ∀ l, weightEqGt p (indWt {l}) s = weightEqGt p (indWt {l}) (Finsupp.single β 1) := fun l => by
    have := weightEq_single_one_pow (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : weightEqGt p (indWt {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [h6, weightEq_single_eq_mul, indWt_eq_one_zero, ite_eq_left rfl, Nat.cast_one, one_mul]
  have h8 : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := one_div_pow_one (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra h9
      rw [h6, weightEq_single_eq_mul, indWt_eq_one_zero, ite_eq_right (Ne.symm h9), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ one_lt2] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (h8 γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (h8 γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, weightEq_single_eq_mul, indWt_eq_one_zero, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨h6, ?_⟩
  have e : affineHeight2 p (Finsupp.single β 1) = β.1.2 * weightEqGt p (indWt {β.1.1}) s := by
    rw [hβ, affineHeight2, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : VarT dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (indWt {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [indWt_eq_one_zero, ite_eq_left (h8 γ hγ).1]
    ring
  rw [e, weightEqGt, affineHeight2, weight_eq_sum2, weight_eq_sum2, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (h8 γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem WeightEqIndWtEq.le_pow_pow_add {l : ι} {n : ℕ} {s : Mon dep} (h : WeightEqIndWtEq p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := zero_lt13 (p := p)
  have h1 : (p : ℝ) ≤ weightEqGt p (indWt {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [weightEqGt, weight_eq_sum2] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, indWt_eq_one_zero]
  gcongr
  split_ifs <;> norm_num

theorem sum_mem_range_pow (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end CoreLib.JetTheory.Jet.NSDepLeMem
