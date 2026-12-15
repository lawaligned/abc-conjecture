module

public import Mathlib
import Arithmetic.CoreLib.NSZeroMemImp.LeAndMaximalZeroMem

@[expose] public section

namespace CoreLib.NSZeroMemImp

variable {A B : Type*}

noncomputable def eqGt3 (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def mul2 (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem add_eq_add (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : eqGt3 c (n + n') = eqGt3 c n + eqGt3 c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem eqGt_single_eq_smul (c : A → B →₀ ℤ) (a : A) (k : ℕ) : eqGt3 c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem mul_add_eq_mul2 (γ : A → ℝ) (n n' : A →₀ ℕ) : mul2 γ (n + n') = mul2 γ n + mul2 γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem mul_single_eq_mul (γ : A → ℝ) (a : A) (k : ℕ) : mul2 γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def eqEqGtMap_zero' (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := eqGt3 c
  map_zero' := Finsupp.sum_zero_index
  map_add' := add_eq_add c

private noncomputable def eqMulMap_zero' (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := mul2 γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := mul_add_eq_mul2 γ

private theorem eqGt_eq2 {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, eqGt3 c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, eqGt3 c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, eqGt3 c n = v := by
  change v ∈ AddMonoidHom.mrange (eqEqGtMap_zero' c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w fn94 hw => exact add_mem fn94 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (eqEqGtMap_zero' c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (eqEqGtMap_zero' c) from neg b) m

private theorem eq_sum_eq_gt (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single_eq_single {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem trace_eq_sum_move {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def closureAbsExistsMemExists (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem closureAbs_le_closureAbs {s t : Set G} (hst : s ⊆ t) : closureAbsExistsMemExists B s ≤ closureAbsExistsMemExists B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem trace_eq_zero {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (fn94 : v ∈ closureAbsExistsMemExists B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ fn94
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trace_eq_sum_move, move_single_eq_single]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem move_eq_smul {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem eqGt_move_eq_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : eqGt3 c (move g n) = move g (eqGt3 c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [eqGt3]
  | add n n' hn hn' => simp only [map_add, add_eq_add, hn, hn']
  | single a k => rw [move_single_eq_single, eqGt_single_eq_smul, eqGt_single_eq_smul, map_nsmul, move_eq_smul hc]

omit [MulAction G B] in
private theorem mul_move_eq_mul {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    mul2 γ (move g n) = mul2 γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, mul_add_eq_mul2, hn, hn']
  | single a k => rw [move_single_eq_single, mul_single_eq_mul, mul_single_eq_mul, hγ]

private theorem mul_le_zero2 {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (h6 : ∀ n : A →₀ ℕ, eqGt3 c n = 0 → mul2 γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : eqGt3 c n ∈ closureAbsExistsMemExists B s) :
    mul2 γ n ≤ 0 := by
  have h9 : eqGt3 c (trace H n) = 0 := by
    rw [← trace_eq_zero hs hn, trace_eq_sum_move, trace_eq_sum_move]
    exact (map_sum (eqEqGtMap_zero' c) _ _).trans (Finset.sum_congr rfl fun h _ => eqGt_move_eq_move hc h n)
  have h8 : mul2 γ (trace H n) = Fintype.card H * mul2 γ n := by
    rw [trace_eq_sum_move, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (eqMulMap_zero' γ) _ _).trans (Finset.sum_congr rfl fun h _ => mul_move_eq_mul hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (h8 ▸ h6 _ h9) hcard

omit [MulAction G A] in
private noncomputable def carrierEqAbsExistsFinset (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), eqGt3 c n - x.1 ∈ closureAbsExistsMemExists B (s : Set G) ∧ mul2 γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [eqGt3], by simp [mul2]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [mul_add_eq_mul2, hn', hm', Prod.snd_add]⟩
    rw [add_eq_add, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (closureAbs_le_closureAbs Set.subset_union_left hn) (closureAbs_le_closureAbs Set.subset_union_right hm)

omit [MulAction G A] in
private theorem eqGt_mul_mem_carrierEq (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (eqGt3 c n, mul2 γ n) ∈ carrierEqAbsExistsFinset G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem single_one_sub_single (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ carrierEqAbsExistsFinset G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [eqGt3]⟩, by simp [mul2]⟩

end Symmetry

theorem le_sum_eq_gt {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (h6 : ∀ n : A →₀ ℕ, eqGt3 c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, eqGt3 c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, eqGt3 c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have h8 : ZeroMemImp (carrierEqAbsExistsFinset G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact mul_le_zero2 hc hγ h6 Subgroup.subset_closure (by simpa using hn)
  have h9 : ∀ v, ∃ t, (v, t) ∈ carrierEqAbsExistsFinset G c γ := fun v => by
    obtain ⟨n, rfl⟩ := eqGt_eq2 pos neg v
    exact ⟨_, eqGt_mul_mem_carrierEq c γ n⟩
  obtain ⟨F, hF⟩ := h8.aux330 h9
  have h10 : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (single_one_sub_single c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (h10 g b) ?_⟩
  · rw [← eq_sum_eq_gt]
    simpa [eqGt_single_eq_smul, mul_single_eq_mul] using hF _ _ (eqGt_mul_mem_carrierEq c γ (Finsupp.single a 1))
  · simpa using h10 g⁻¹ (g • b)

end CoreLib.NSZeroMemImp
