module

public import Arithmetic.CoreLib.Networks.ExistsFintypeImpFintypeImp
public import Arithmetic.CoreLib.Networks.EqOptionEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq4

variable {A B N N' M Q ι κ : Type} [Fintype A] [Fintype B] [Fintype N] [Fintype N'] [Fintype M] [Fintype Q]
  [Fintype ι] [Fintype κ]

def oneDefFintype (φ : B × N → A × N') (β : B × N) : A × N' × Unit := ((φ β).1, (φ β).2, ())

def fn241 (N' M : Type) [Fintype N'] [Fintype M] (q : Q → Plane) (δ : ℝ) : LabelledNetwork (N' × Unit) :=
  (LabelledNetwork.eqEq8 N').mul (eqOptionEq M q δ)

def PushMulEqEq (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → Plane) (δ : ℝ) (e' : LabelledNetwork B) (e : LabelledNetwork A) : Prop :=
  (push (e'.mul (LabelledNetwork.eqEq8 N)) (oneDefFintype φ)).Eq16 (e.mul (fn241 N' M q δ))

omit [Fintype A] [Fintype B] [Fintype N] [Fintype N'] in
theorem injective_oneDef {φ : B × N → A × N'} (hφ : Function.Injective φ) : Function.Injective (oneDefFintype φ) :=
  fun _ _ h => hφ (Prod.ext (congrArg (·.1) h) (congrArg (·.2.1) h))

omit [Fintype A] [Fintype B] in
theorem pushMul {φ : B × N → A × N'} (hφ : Function.Injective φ) (c : B × N → M) (q : Q → Plane) {δ : ℝ}
    {e' : LabelledNetwork B} {e : LabelledNetwork A} {ψ' ψ} (o1 : OneEqOneZeroNe e' ψ') (he : OneEqOneZeroNe e ψ)
    (h6 : ∀ α α', (∀ l, e.d l = 0 → ψ α l = ψ α' l) → α = α')
    (h8 : ∀ l, e'.d l = 0 ∨ (∃ p, q p = e'.d l) ∧ ∀ β β', c β = c β' →
      (∀ l', e.d l' = e'.d l → ψ (φ β).1 l' = ψ (φ β').1 l') → ψ' β.1 l = ψ' β'.1 l)
    (hw : e'.field7 ≤ e.field7 + δ) : PushMulEqEq φ M q δ e' e := by
  classical
  let χ : B × N → ∀ l, (e.mul (fn241 N' M q δ)).X l := fun β =>
    Sum.rec (ψ (φ β).1) (Sum.rec (fun _ => (φ β).2) fun _ => c β)
  have h9 : ∀ β β', (∀ l, (e.mul (fn241 N' M q δ)).d l = 0 → χ β l = χ β' l) → β = β' := fun β β' h =>
    hφ (Prod.ext (h6 _ _ fun l hl => h (.inl l) hl) (h (.inr (.inl ())) rfl))
  refine push2 (injective_oneDef hφ) (o1.mul (OneEqOneZeroNe.eqEq8 N)) χ ?_ (fun β => ?_) (fun α x β h h₀ => ⟨β, ?_⟩)
    ?_ ?_ ?_
  · rintro (l | l | l) x
    exacts [he.wt l x, rfl, rfl]
  · have h₃ : (eqOptionEq M q δ).T () (fun _ => c β) = 1 := ite_eq_left fun _ _ => rfl
    exact (congrArg₂ (· * ·) (he.one _)
      ((congrArg₂ (· * ·) ((OneEqOneZeroNe.eqEq8 N').one (φ β).2) h₃).trans (mul_one 1))).trans (mul_one 1)
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
    obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h₂
    have h₁ := he.eq322 h₁
    have h₂ := (OneEqOneZeroNe.eqEq8 N').eq322 h₂
    have h₃ : ∀ u v, x (.inr (.inr u)) = x (.inr (.inr v)) := by_contra fun H => h₃ (ite_eq_right H)
    have hα : α.1 = (φ β).1 := h6 _ _ fun l hl => (congrFun h₁ l).symm.trans (h₀ (.inl l) hl)
    refine ⟨Prod.ext hα (Prod.ext ((congrFun h₂ ()).symm.trans (h₀ (.inr (.inl ())) rfl)) rfl), funext ?_⟩
    rintro (l | l | l)
    · exact (congrFun h₁ l).trans (by rw [hα])
    · exact h₀ _ rfl
    · exact (h₃ l none).trans (h₀ (.inr (.inr none)) rfl)
  · rintro (l | l)
    · exact (h8 l).imp_right fun h => ⟨.inr (.inr (some _)), h.1.choose_spec⟩
    · exact .inl rfl
  · rintro (l | l) β β' h
    · rcases h8 l with h₀ | ⟨⟨p, hp⟩, h₀⟩
      · rw [h9 β β' fun l' hl' => h l' (hl'.trans h₀.symm)]
      · exact h₀ β β' (h (.inr (.inr (some p))) hp) fun l' hl' => h (.inl l') hl'
    · rw [h9 β β' h]
  · change e'.field7 + 0 ≤ e.field7 + (0 + δ)
    rwa [add_zero, zero_add]

theorem eqEq_field_eq_zero (A : Type) [Fintype A] : (LabelledNetwork.eqEq8 A).field23 = 0 := by simp [LabelledNetwork.field23, LabelledNetwork.eqEq8]

private theorem field_le {q : Q → Plane} {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R) (δ : ℝ) :
    (fn241 N' M q δ).field23 ≤ R := by
  rw [fn241, LabelledNetwork.mul_field_eq_max, eqEq_field_eq_zero]
  exact max_le hR (Real.iSup_le (norm_eqOption_norm_le hR hq δ) hR)

theorem eqGt_one_le_eqGt (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → Plane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → LabelledNetwork B} {a' : ι → LabelledNetwork B} {b : κ → LabelledNetwork A} {a : ι → LabelledNetwork A} (hb : ∀ k, PushMulEqEq φ M q δ (b' k) (b k))
    (ha : ∀ i, PushMulEqEq φ M q δ (a' i) (a i)) (rb' : ∀ k, (b' k).field23 ≤ R) (ra' : ∀ i, (a' i).field23 ≤ R)
    (falseTrueLemma : ∀ k, (b k).field23 ≤ R) (h6 : ∀ i, (a i).field23 ≤ R) (m : Matrix κ ι ℚ) :
    (eqGt20 1 b' a' m).ex F 1 ≤ (eqGt20 1 b a m).ex F 1 * Real.exp
      (Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) + 2 * δ +
        2 * Real.pi * R * Real.log (Fintype.card M) +
        7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) := by
  have up := (aux203 F (s := 1) one_pos b' a' m (fun _ : Unit => LabelledNetwork.eqEq8 N) (fun _ : Unit => LabelledNetwork.eqEq8 N) 1
    hR rb' ra' (fun _ => (eqEq_field_eq_zero N).trans_le hR) fun _ => (eqEq_field_eq_zero N).trans_le hR).1
  have down := (aux203 F (s := 1) one_pos b a m (fun _ : Unit => fn241 N' M q δ)
    (fun _ : Unit => fn241 N' M q δ) 1 hR falseTrueLemma h6 (fun _ => field_le hR hq δ) fun _ => field_le hR hq δ).2
  have mid := Network.Eq16.le257 F (eqGt38 (s := 1) (fun k : κ × Unit => hb k.1) (fun i : ι × Unit => ha i.1)
    (Matrix.kroneckerMap (· * ·) m (1 : Matrix Unit Unit ℚ))) one_pos
  have cat : (paired 1 (fn241 N' M q δ) (fn241 N' M q δ)).ex F 1 ≤
      Real.exp ((2 * δ + 2 * Real.pi * R * Real.log (Fintype.card M)) / 1) := by
    rw [fn241, paired_mul_eq_paired_mul_paired, paired_eqEq_eq_one F zero_le_one, one_mul]
    exact paired_eqOption_le_exp F hR hq δ one_pos
  rw [eqGt_unit_eq_gt, paired_eqEq_eq_one F zero_le_one, mul_one, eqGt_eq_exp_mul F (injective_oneDef hφ)] at up
  rw [eqGt_unit_eq_gt] at down
  refine up.trans ((mul_le_mul_of_nonneg_left (mid.trans (down.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left cat (Network.zero_le14 _ _ _)) (Real.exp_pos _).le))) (Real.exp_pos _).le).trans_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_unique, mul_one, one_mul, div_one, Nat.cast_mul, Real.exp_add]
  ring

def Eq7 (R : ℝ) (e' e : LabelledNetwork A) : Prop := ∃ f, e'.ExistsFintypeImpPlaneNorm R f ∧ f.ExistsFintypeImpFintypeImp e

theorem Eq7.up {R : ℝ} {e' e : LabelledNetwork A} (h : Eq7 R e' e) (c : ℝ) : Eq7 R (e'.up c) (e.up c) :=
  let ⟨_, h₁, h₂⟩ := h
  ⟨_, h₁.up c, h₂.up c⟩

theorem Eq7.mul {R : ℝ} {e' e : LabelledNetwork A} {f' f : LabelledNetwork B} (h : Eq7 R e' e) (h' : Eq7 R f' f) :
    Eq7 R (e'.mul f') (e.mul f) :=
  let ⟨_, h₁, h₂⟩ := h
  let ⟨_, h₁', h₂'⟩ := h'
  ⟨_, h₁.mul h₁', h₂.mul h₂'⟩

def ExistsAndPushMul (φ : B × N → A × N') (M : Type) [Fintype M] (q : Q → Plane) (δ R : ℝ) (e' : LabelledNetwork B) (e : LabelledNetwork A) : Prop :=
  ∃ f' f, e'.Eq16 f' ∧ PushMulEqEq φ M q δ f' f ∧ Eq7 R f e ∧ f'.field23 ≤ R ∧ f.field23 ≤ R

theorem eqGt_one_le_exp (F : Flat) [Nonempty A] [Nonempty B] [Nonempty N] [Nonempty N'] [Nonempty M]
    {φ : B × N → A × N'} (hφ : Function.Injective φ) {q : Q → Plane} {δ R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, ‖q p‖ ≤ R)
    {b' : κ → LabelledNetwork B} {a' : ι → LabelledNetwork B} {b : κ → LabelledNetwork A} {a : ι → LabelledNetwork A} (hb : ∀ k, ExistsAndPushMul φ M q δ R (b' k) (b k))
    (ha : ∀ i, ExistsAndPushMul φ M q δ R (a' i) (a i)) (m : Matrix κ ι ℚ) {D μ : ℝ}
    (hD : Real.log (Fintype.card A * Fintype.card N') - Real.log (Fintype.card B * Fintype.card N) ≤ D)
    (hμ : Real.log (Fintype.card M) ≤ μ) :
    (eqGt20 1 b' a' m).ex F 1 ≤ Real.exp (D + 2 * δ + 2 * Real.pi * R * μ +
      14 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ))) * (eqGt20 1 b a m).ex F 1 := by
  choose b₁ b₂ hb₁ hb₂ x2 x3 x4 using hb
  choose a₁ a₂ ha₁ ha₂ ha₃ x5 x6 using ha
  choose b₃ x2 x7 using x2
  choose a₃ ha₃ x8 using ha₃
  have h₁ := Network.Eq16.le257 F (eqGt38 (s := 1) hb₁ ha₁ m) one_pos
  have h₂ := eqGt_one_le_eqGt F hφ hR hq hb₂ ha₂ x3 x5 x4 x6 m
  have h₃ := eqGt_le_eqGt_mul F (s := 1) one_pos hR x2 ha₃ m
  have h₄ := eqGt_le_eqGt8 F (s := 1) one_pos x7 x8 m
  refine h₁.trans (h₂.trans ((mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right h₄
    (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_))
  rw [mul_assoc, mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Network.zero_le14 _ _ _)
  have := mul_le_mul_of_nonneg_left hμ (by positivity : 0 ≤ 2 * Real.pi * R)
  linarith

omit [Fintype A] [Fintype B] in
theorem fin_injective_and_one_of_exists_fin {m lo : ℕ} (τ : Fin m → A → B) (S : B → Finset (Fin m))
    (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, lo ≤ #(S x)) :
    ∃ φ : B × Fin lo → A × Fin m, Function.Injective φ ∧ ∀ β, τ (φ β).2 (φ β).1 = β.1 := by
  choose f hf using fun x => Function.Embedding.exists_of_card_le_finset ((Fintype.card_fin lo).trans_le (h x))
  choose ω hω using fun (β : B × Fin lo) => (hS _ _).1 (mem_coe.1 (hf β.1 ⟨β.2, rfl⟩))
  refine ⟨fun β => (ω β, f β.1 β.2), ?_, hω⟩
  rintro ⟨x, r⟩ ⟨x', r'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : x = x' := (hω (x, r)).symm.trans (by rw [h₁, h₂]; exact hω (x', r'))
  exact Prod.ext rfl ((f x).injective h₂)

omit [Fintype A] [Fintype B] in
theorem fin_injective_and_one {m hi : ℕ} (τ : Fin m → A → B) (hτ : ∀ c, Function.Injective (τ c))
    (S : B → Finset (Fin m)) (hS : ∀ x c, c ∈ S x ↔ ∃ ω, τ c ω = x) (h : ∀ x, #(S x) ≤ hi) :
    ∃ φ : A × Fin m → B × Fin hi, Function.Injective φ ∧ ∀ β, (φ β).1 = τ β.2 β.1 := by
  have f : ∀ x, S x ↪ Fin hi := fun x =>
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using h x)).some
  have key : ∀ x x' c c', x = x' → f x c = f x' c' → c.1 = c'.1 := by
    rintro x _ c c' rfl H
    rw [(f x).injective H]
  refine ⟨fun β => (τ β.2 β.1, f _ ⟨β.2, (hS _ _).2 ⟨β.1, rfl⟩⟩), ?_, fun _ => rfl⟩
  rintro ⟨ω, c⟩ ⟨ω', c'⟩ H
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj H
  obtain rfl : c = c' := key _ _ _ _ h₁ h₂
  exact Prod.ext (hτ c h₁) rfl

end CoreLib.Networks.NSEq4
