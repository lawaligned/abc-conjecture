module

public import Arithmetic.CoreLib.ImpZeroImp.PullbackEq
public import Arithmetic.CoreLib.NSComapImpZero.MulLiftOneMul

@[expose] public section

open Finset Filter Topology

namespace CoreLib.NSComapImpZero

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def average (F : ImpZeroImp P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : Struct33 (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.pullback (Sum.elim id (σ ω))).val x

variable (F : ImpZeroImp P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem zero_le_average (hw : ∀ ω, 0 ≤ w ω) (x : Struct33 (P ⊕ Z)) : 0 ≤ average F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (ImpZeroImp.zero_le29 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem average_defSum_push_eq (x : Struct33 (P ⊕ Z)) : average F w σ (defSumLogStruct (push x.y x.T) id) = average F w σ x :=
  sum_congr rfl fun ω _ => congrArg (w ω * ·) ((F.pullback (Sum.elim id (σ ω))).push' x.y x.T id)

theorem average_defSum_tensorProd_eq {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    average F w σ (defSumLogStruct (tensorProd S T) id) = average F w σ (defSumLogStruct S id) + average F w σ (defSumLogStruct T id) := by
  simp only [average, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => congrArg (w ω * ·) (ImpZeroImp.mul _ S T id hS hT)

theorem average_defSum_imp_unit : average F w σ (defSumLogStruct (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  refine sum_eq_zero fun ω _ => ?_
  have := (F.pullback (Sum.elim id (σ ω))).twistBy (A := Unit) (id : P ⊕ Z → P ⊕ Z)
  have e : allEq (A := Unit) (univ : Finset (P ⊕ Z)) = fun _ => 1 := funext fun z => by simp [allEq]
  rw [e, Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero] at this
  rw [this, mul_zero]

theorem defSum_sumImp_le_defSum [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) (s : Z → P) :
    F.val (defSumLogStruct (fn3.sumImpProd f W) id) ≤ F.val (defSumLogStruct W (Sum.elim id s)) := by
  refine le_trans ?_ (F.eq52 (S := fn3.eqGtInlLemmaImp Z (fn3.sumImpProd f W)) (existsImp_eqGt_sumImp f W) (Sum.elim id s))
  exact F.defSum_le_defSum_comp (Sum.elim id s) (fn3.sumImpProd f W) (fn3.eqGtInlLemmaImp Z (fn3.sumImpProd f W)) (fun _ _ => 1) (fun _ a => a)
    (fun z => by rw [prod_const_one, one_mul]; rfl) id

theorem defSum_sumImp_le_average [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {X : Type} [Fintype X]
    (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ) : F.val (defSumLogStruct (fn3.sumImpProd f W) id) ≤ average F w σ (defSumLogStruct W id) :=
  calc F.val (defSumLogStruct (fn3.sumImpProd f W) id) = ∑ ω, w ω * F.val (defSumLogStruct (fn3.sumImpProd f W) id) := by rw [← sum_mul, hw1, one_mul]
    _ ≤ _ := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (defSum_sumImp_le_defSum F f W (σ                               ω)) (hw ω)

def absZeroLt (w : Ω → ℝ) (G : ℝ) : Set (NSAux31.FinFintypeImpAttributeFin ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (average F w σ (defSumLogStruct b.1.f id) / G) ≤ b.2)}

theorem struct_eqZero_absZero [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    Struct64 (F.eqZeroExp id G) (absZeroLt F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (average F w σ (defSumLogStruct (fun _ : P ⊕ Z → Unit => 1) id) / G) ≤ 1
    rw [average_defSum_imp_unit, zero_div, Real.exp_zero]⟩
  mul b hb b' hb' := ⟨mul_pos hb.1 hb'.1, fun h => by
    have h₁ : b.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_left (congrFun e _) _)
    have h₂ : b'.1.f ≠ 0 := fun e => h (funext fun z => mul_eq_zero_of_right _ (congrFun e _))
    show Real.exp (average F w σ (defSumLogStruct (tensorProd b.1.f b'.1.f) id) / G) ≤ b.2 * b'.2
    rw [average_defSum_tensorProd_eq F σ h₁ h₂, add_div, Real.exp_add]
    exact mul_le_mul (hb.2 h₁) (hb'.2 h₂) (Real.exp_pos _).le hb.1.le⟩
  pos b hb := hb.1
  le b hb f := by
    unfold ImpZeroImp.eqZeroExp
    split_ifs with h
    · exact hb.1.le
    · have h₁ : b.1.f ≠ 0 := fun e => h (funext fun x => by simp [fn3.sumImpProd, e])
      exact (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (defSum_sumImp_le_average F σ hw hw1 f _) hG.le)).trans (hb.2 h₁)

omit [Fintype Z] [DecidableEq Z] in
theorem mul_log_eqZero_mulFin {G : ℝ} (hG : 0 < G) (x : Struct33 P) :
    G * Real.log (F.eqZeroExp id G (NSAux31.mulFinFintypeEq (push x.y x.T))) = F.val x := by
  have hx : F.val (defSumLogStruct (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold ImpZeroImp.eqZeroExp
  split_ifs with h
  · have h' : push x.y x.T = 0 := h
    rw [← hx, h', F.zero, Real.log_zero, mul_zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne', hx]

theorem pullback_inl_eq_and_le [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.pullback Sum.inl = F ∧ ∀ x, G.val x ≤ average F w σ x := by
  have hs : 0 < F.g (id : P → P) + 1 := by linarith [F.zero_le8 (id : P → P)]
  obtain ⟨φ, hφ, hu, h6⟩ := (struct_eqZero_absZero F σ hw hw1 hs).of_exists_finFintype (F.struct_eqZero id (by linarith) hs)
  obtain ⟨G, hG⟩ := ImpZeroImp.eq_log_mulFin_push hφ
  refine ⟨G.rescaleBy _ hs.le, ImpZeroImp.ext (funext fun x => ?_), fun x => ?_⟩
  · rw [← mul_log_eqZero_mulFin F hs x, ← h6]
    exact congrArg (_ * ·) (hG _)
  · by_cases hT : x.T = 0
    · have : G.val x = 0 := (congrArg (fun T => G.val (defSumLogStruct T x.y)) hT).trans (G.zero _)
      rw [ImpZeroImp.rescaleBy_eq_mul, this, mul_zero]
      exact zero_le_average F σ hw x
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hT x.y)
      have hle := hu (NSAux31.mulFinFintypeEq (push x.y x.T), Real.exp (average F w σ (defSumLogStruct (push x.y x.T) id) / (F.g id + 1)))
        ⟨Real.exp_pos _, fun _ => le_rfl⟩
      rw [ImpZeroImp.rescaleBy_eq_mul, hG, ← le_div_iff₀' hs, ← average_defSum_push_eq,
        Real.log_le_iff_le_exp (one_pos.trans_le (hφ.one_le15 _ t ht))]
      exact hle

end finite

structure ComapImpZeroImp (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, ImpZeroImp Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : ImpZeroImp Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.pullback f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z] (F : ImpZeroImp P)
    (σ : Ω → Z → P), 𝒞 F → ∃ G : ImpZeroImp (P ⊕ Z), 𝒞 G ∧ G.pullback Sum.inl = F ∧ ∀ x, G.val x ≤ average F w σ x

theorem ComapImpZeroImp.eq7 [Nonempty P] {𝒞 : ∀ {Q : Type}, ImpZeroImp Q → Prop} (h𝒞 : ComapImpZeroImp w 𝒞) (hF : 𝒞 F)
    (s : Finset (P ⊕ Z)) : ∃ G : ImpZeroImp (P ⊕ Z), 𝒞 G ∧
      (∀ x : Struct33 P, (∀ v, .inl (x.y v) ∈ s) → (G.pullback Sum.inl).val x = F.val x) ∧
      ∀ x : Struct33 (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ average F w σ x := by
  classical
  inhabit P
  let A := Option s.toLeft ⊕ Ω × s.toRight
  let ι : A → P := Sum.elim (fun o => o.elim default Subtype.val) fun q => σ q.1 q.2
  let ρ : P → A := fun p => .inl (if h : p ∈ s.toLeft then some ⟨p, h⟩ else none)
  let τ : P ⊕ Z → A ⊕ s.toRight := Sum.elim (fun p => .inl (ρ p))
    fun z => if h : z ∈ s.toRight then .inr ⟨z, h⟩ else .inl default
  have hρ : ∀ p, .inl p ∈ s → ι (ρ p) = p := fun p hp => by simp [ι, ρ, hp]
  obtain ⟨G, hmem, hG, hle⟩ := h𝒞.ext (F.pullback ι) (fun ω (z : s.toRight) => (.inr (ω, z) : A)) (h𝒞.comap ι hF)
  refine ⟨G.pullback τ, h𝒞.comap τ hmem, fun x hx => ?_, fun x hx => ?_⟩
  · have e : ι ∘ ρ ∘ x.y = x.y := funext fun v => hρ _ (hx v)
    calc ((G.pullback τ).pullback Sum.inl).val x = (G.pullback Sum.inl).val (defSumLogStruct x.T (ρ ∘ x.y)) := rfl
      _ = F.val (defSumLogStruct x.T (ι ∘ ρ ∘ x.y)) := by rw [hG]; rfl
      _ = F.val x := by rw [e]
  · refine (hle (defSumLogStruct x.T (τ ∘ x.y))).trans (le_of_eq (sum_congr rfl fun ω _ => ?_))
    have e : ι ∘ Sum.elim id (fun z : s.toRight => (.inr (ω, z) : A)) ∘ τ ∘ x.y = Sum.elim id (σ ω) ∘ x.y := by
      funext v
      have fn94 := hx v
      simp only [Function.comp]
      rcases hy : x.y v with p | z <;> rw [hy] at fn94
      · exact hρ p fn94
      · simp [ι, τ, fn94]
    exact congrArg (fun y => w ω * F.val (defSumLogStruct x.T y)) e

theorem mem27 {Q : Type} (x : Struct33 Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  filter_upwards [eventually_ge_atTop (univ.image x.y)] with s hs v
  exact hs (mem_image_of_mem _ (mem_univ v))

theorem ComapImpZeroImp.aux339 [Nonempty P] {𝒞 : ∀ {Q : Type}, ImpZeroImp Q → Prop} (h𝒞 : ComapImpZeroImp w 𝒞) (hmem : 𝒞 F) :
    ∃ G : ImpZeroImp (P ⊕ Z), (∀ O, (∀ H : ImpZeroImp (P ⊕ Z), 𝒞 H → H.Struct19 O) → G.Struct19 O) ∧ G.pullback Sum.inl = F ∧
      ∀ x, G.val x ≤ average F w σ x := by
  classical
  choose H hH hF hle using h𝒞.eq7 F σ hmem
  let 𝒰 : Ultrafilter (Finset (P ⊕ Z)) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset (P ⊕ Z))) ≤ atTop := Ultrafilter.of_le _
  have h6 : ∀ x, ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), (H s).val x ≤ average F w σ x := fun x =>
    ((mem27 x).filter_mono h𝒰).mono fun s hs => hle s x hs
  obtain ⟨G, hG, x2⟩ := ImpZeroImp.aux232 𝒰 H fun p q => ⟨_, (h6 _).mono fun s hs =>
    div_le_div_of_nonneg_right hs (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O h => x2 O (.of_forall fun s => h _ (hH s)), ImpZeroImp.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) (h6 x)⟩
  refine tendsto_nhds_unique (hG (defSumLogStruct x.T (Sum.inl ∘ x.y))) (tendsto_const_nhds.congr' ?_)
  exact ((mem27 (defSumLogStruct x.T (Sum.inl ∘ x.y))).filter_mono h𝒰).mono fun s hs => (hF s x hs).symm

theorem pullback_inl_eq_and_le_average [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.pullback Sum.inl = F ∧ ∀ x, G.val x ≤ average F w σ x :=
  have all : ComapImpZeroImp w fun _ => True :=
    ⟨fun _ _ => trivial, fun F σ _ => (pullback_inl_eq_and_le F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩
  (all.aux339 F σ trivial).imp fun _ h => h.2

theorem struct_imp_struct_and [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : ImpZeroImp (P ⊕ Z), (∀ O, F.Struct19 O → G.Struct19 O) ∧
    G.pullback Sum.inl = F ∧ ∀ x, G.val x ≤ average F w σ x := by
  rcases isEmpty_or_nonempty Ω with x2 | ⟨⟨x3⟩⟩
  · simp at hw1
  refine ⟨F.pullback (Sum.elim id (σ x3)), fun O h => ImpZeroImp.Struct19.pullback h _, ImpZeroImp.ext rfl, fun x => le_of_eq ?_⟩
  rw [← one_mul (ImpZeroImp.val _ x), ← hw1, sum_mul]
  exact sum_congr rfl fun ω _ => congrArg (fun y => w ω * F.val (defSumLogStruct x.T y)) (Subsingleton.elim ..)

theorem pullback_inl_eq_and [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : ImpZeroImp (P ⊕ Z), G.pullback Sum.inl = F ∧ ∀ x, G.val x ≤ average F w σ x :=
  (struct_imp_struct_and F σ hw1).imp fun _ h => h.2

end CoreLib.NSComapImpZero
