import Arithmetic.ExplicitBounds.Zero.ElimEqGtCoeffZero

section

noncomputable section
namespace ExplicitBounds2.NS393.Zero4
open MvPolynomial NSAux32 CoreLib.JetTheory.Jet
open Fintype (card)
open NS393.Zero4.FactPrimeField4

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def mulInrNone {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : Alg K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    Alg K fun _ : OptionFinOptionFinDef ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma alg_eq_gt_add_one_pow_mem {ι : Type} {K : Type} [Field K] (v : VarT fun _ : ι => m + 1)
    (fn94 : v.1.2 = 0) (a : ℕ) :
    (X v : Alg K fun _ : ι => m + 1) ^ a ∈ wtLE p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [mem_wtLE_dep_iff]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : VarT (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * varWt p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [varWt, fn94, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma prod_mem_alg_eq {ι κ : Type} {K : Type} [Field K] (v : κ → VarT fun _ : ι => m + 1)
    (fn94 : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : Alg K fun _ : ι => m + 1) ^ b j) ∈
      wtLE p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [mem_wtLE_dep_iff]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : Alg K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [wdeg]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mul_mem_wtLE_dep_add (alg_eq_gt_add_one_pow_mem (p := p) (K := K) (v j) (fn94 j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma rename_varT_eq_gt {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : Alg K fun _ : ι => m + 1} (hR : R ∈ wtLE p _ K 1 γ) :
    (rename (fun v : VarT (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      VarT fun _ : ζ => m + 1)) R : Alg K fun _ : ζ => m + 1) ∈ wtLE p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := mem_wtLE_dep_iff.1 hR
  refine mem_wtLE_dep_iff.2 ?_
  have hinj : Function.Injective (fun v : VarT (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      VarT fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [wdeg]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma mulInr_eq_mem_wtLE {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : Alg K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ wtLE p _ K 1 γ) :
    mulInrNone (m := m) c a b R₀ ∈ wtLE p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : Alg K fun _ : OptionFinOptionFinDef ι r' r => m + 1) ∈ wtLE p _ K 1 0 := by
    rw [mem_wtLE_dep_iff]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [wdeg]
  have h1 := mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add (mul_mem_wtLE_dep_add hC (alg_eq_gt_add_one_pow_mem (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : VarT fun _ : OptionFinOptionFinDef ι r' r => m + 1) rfl a))
    (prod_mem_alg_eq (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      VarT fun _ : OptionFinOptionFinDef ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (rename_varT_eq_gt (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma mulInr_eq_algebraMap_mul {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : Alg K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : WittPt p (OptionFinOptionFinDef ι r' r) S) :
    ev K _ z (mulInrNone (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold mulInrNone
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact CoreLib.JetTheory.Jet.eq_one_coeff_one z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact CoreLib.JetTheory.Jet.eq_one_coeff_one z _
  · exact aeval_rename _ _ _

private lemma mem_wtLE2 {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : Alg K dep} (h : R ∈ wtLE p dep K ω γ) (hγ : γ ≤ γ') : R ∈ wtLE p dep K ω γ' := by
  rw [mem_wtLE_dep_iff] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma impBool_eq_mul {F : Type} [Field F] {impBoolImp b U E f3 n1 f4 zeroDefGe X x2 x3 x4 x5 x6 : F}
    (hR : U * (x6 * impBoolImp) = X * x5) (hMp : x6 * x4 = E * f4) (h8 : E * f3 = 1)
    (h12 : n1 * f4 = zeroDefGe) (hP : x2 * x3 = x4) (hβ : b * zeroDefGe * U = X * x3)
    (h6 : U * E * f4 * x3 ≠ 0) : impBoolImp = b * (f3 * n1 * x2 * x5) := by
  apply mul_left_cancel₀ h6
  linear_combination (-(U * x3 * impBoolImp)) * hMp + (x3 * x4) * hR -
    (U * f4 * n1 * x2 * x3 * b * x5) * h8 - (U * b * x5 * x2 * x3) * h12 -
    (U * b * x5 * zeroDefGe) * hP - (x4 * x5) * hβ

end Section

private lemma sum_mul_div_eq {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem factPrime70 : FactPrimeImpFactPrimeImpFactPrime := by
  intro hInv hNO x2 x3 p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ h8 hx x4 hν
    x5 θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x6, x7, x8, x9⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := pred_shift_and_shift x Q x6
  have hT := mulSum_elimEq_shift_ne hInv Q x A ν w hx hw x4 x5 hP
  set T := mulSum p m (elimEqGtCoeffZero x ν) (eq7 p m w (shift p m x Q)) with x10
  obtain ⟨I, hI, x11⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => pdeg p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → elimEqGtCoeffZero x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, pdeg p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := sum_mem_pdeg_le _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold eq7 at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := pdeg_le_pdeg x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (x7 c hc l))
  have hper : ∀ k : Fin r, pdeg p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' h6
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact h6 (by simp [elimEqGtCoeffZero, hl]))
    simpa using this
  have x12 : ∑ i, pdeg p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (NSEq.eval₂HomMapAlgebraMap p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have x13 := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w x8
    (fun i j _ => by rw [hρ i]) h8 htan hw I hI
  have h9 : ∀ j : Fin r, l' * p ^ m ≤ pdeg p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => pdeg p I (.inr k))
      (Finset.mem_univ j)
    have h10 : ∑ k ∈ Finset.univ.erase j, pdeg p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have h11 : wdeg p 1 I ≤ θ := by
    rw [FactPrimeField4.wdeg_eq_sum_pdeg_div, div_le_iff₀ hpos]
    exact_mod_cast x12
  refine ⟨elimEqGenPtEq (p := p) (m := m) K σ r' r w Q I, elimEq_eq_mem_wtLE D w Q x7 I, ?_, ?_⟩
  · rw [elim_elimEq_eq_mulSum]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ x14 he₀
  obtain ⟨R₀, hR₀, x15⟩ := x3 p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (x9 e ε N x14) h11
  refine ⟨mulInrNone (m := m) ((e₀ : K)⁻¹ ^ (∑ i, pdeg p I i)) (θ * p ^ m - ∑ a, pdeg p I (.inl a))
    (fun j => pdeg p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine mem_wtLE2 (mulInr_eq_mem_wtLE _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, pdeg p I (.inl a) + ∑ j, (pdeg p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (pdeg p I (.inr j) - l' * p ^ m) ≤ ∑ j, pdeg p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, pdeg p I (.inr j) ≤ ∑ i, pdeg p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, pdeg p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have h14 : (((θ * p ^ m - ∑ a, pdeg p I (.inl a) +
        ∑ j, (pdeg p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at h14 ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy x16 hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', WittPt.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have h15 : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := shift_map_ringHom_eq (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : Pred43 p m w (shift p m x' Q) := h15 ▸ map_eq_map11 _ hw
  have hwI := weight_eq_gt_pow (p := p) (m := m) (elimEqGtCoeffZero x ν) w _ I hI
  have hR := x15 Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := x16
  choose fieldDefAddAbs x17 using hA1
  choose x18 x19 sumImpProd h16 h17 x20 using hA2
  set E : Ω' := (e₀ : Ω') with x21
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * x19 j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * sumImpProd j i / π₀ (some j)) a) b
  let f3 : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * fieldDefAddAbs a' k) (fun j => E * x18 j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (elimEqGtCoeffZero x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * f3 k a := by
    funext l a
    have h18 : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', WittPt.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := x17 a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * fieldDefAddAbs a k) := by
        rw [← h]
        field_simp
      rw [h18, hY]
      simp only [Fintype.sum_sum_type, elimEqGtCoeffZero, M, f3, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := x20 j l
      simp only at h
      have h19 : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * x18 j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * x19 j a +
            Sum.elim (fun _ => 0) (sumImpProd j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [h18, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, elimEqGtCoeffZero, M, f3]
        simp only [sum_mul_div_eq]
        ring
      · simp [Fintype.sum_sum_type, elimEqGtCoeffZero, M, f3]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sum_mul_div_eq]
        ring
  have h20 : mulSum p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (eq7 p m w (shift p m x' Q)) =
      mulSum p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, h15, ← map_eq_map14,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw x4
        Ω' _ f3, x10, mulSum_map_eq_mulSum_eq_gt_map, mulSum_eq_mulSum_eq_gt_sum_mul]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, h17 j i (by rw [Fin.lt_def]; omega)]
  have h22 := mulSum_coeff_eq_prod_pow_pdeg_mul x2 (T.map (algebraMap Ω Ω')) I M
    (fun I' h => x11 I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [h20, h22, MvPolynomial.coeff_map] at hR
  have h24 := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at h24
  rw [elim_elimEq_eq_mulSum, mulInr_eq_algebraMap_mul]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at h24
  have h25 : ∀ o, π₀ o ≠ 0 := hπ
  have x22 : ∑ a, pdeg p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ x12
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ pdeg p I i) * ∏ j, π₀ (some j) ^ pdeg p I (.inr j) =
      E ^ (∑ i, pdeg p I i) * π₀ none ^ (∑ a, pdeg p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ pdeg p I (.inr j) * π₀ (some j) ^ pdeg p I (.inr j) =
        E ^ pdeg p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, h16, mul_one]
      field_simp [h25 (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine impBool_eq_mul hR hMp (E := E ^ (∑ i, pdeg p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, pdeg p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel x22]) ?_ h24 ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (pdeg p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ pdeg p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (h9 j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (h25 none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => h25 (some j)

end ExplicitBounds2.NS393.Zero4
