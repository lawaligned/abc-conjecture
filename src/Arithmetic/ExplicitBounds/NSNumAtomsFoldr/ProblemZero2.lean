import Arithmetic.ExplicitBounds.NSNumAtomsFoldr.StructImpDepBoolZero

noncomputable section

namespace ExplicitBounds2.NSNumAtomsFoldr
open CoreLib Arithmetic2
open CoreLib.JetTheory (Term ZeroZero2)
open scoped NNReal

variable {T : Arithmetic2.Problem} {s : ZeroZero2} {m : ℕ}

private theorem one_le9 (h : WellFormedLeOne T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.wellFormed.card.2.2.trans_le h.le17)

private theorem abs_le_mul_pow2 (h : WellFormedLeOne T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := one_le9 h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem one_le_pow3 (h : WellFormedLeOne T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (one_le9 h)

private theorem eq337 (h : T.WellFormed) (l : T.ι) : ∃ β : G.Struct4 T.dep, G.Struct4.eq38 β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem o097893_dep_le_pow (h : T.WellFormed) (U : Finset T.ι) : G.o097893 T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (G.Struct4 T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem pred52 (h : WellFormedLeOne T s m) {a : StructImpDepBoolZero T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (h6 : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (h9 : |a.β| ≤ 2 * (m : ℝ) ^ 3) : StructImpDepBoolZero.Pred6 T m a :=
  ⟨hle, h6, h9, fun _ => hy ▸ h.wellFormed.zero⟩

private theorem single_one_ge_zero (β β' : G.Struct4 T.dep) :
    (Pi.single β (1 : ℝ≥0) : G.Struct4 T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | x2 <;> simp [*]

private theorem pred_dep_and_dep (h : WellFormedLeOne T s m) (β : G.Struct4 T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    StructImpDepBoolZero.Pred6 T m (G.ZeroZero2.fn269 T.dep β α) ∧ StructImpDepBoolZero.Le4 T (G.ZeroZero2.fn269 T.dep β α) :=
  ⟨pred52 h rfl (fun β' => ⟨single_one_ge_zero β β', single_one_ge_zero β β'⟩)
    ⟨β, .inl (by simp [G.ZeroZero2.fn269])⟩ hα, rfl, le_rfl⟩

private theorem pred_zero_single_one (h : WellFormedLeOne T s m) (β : G.Struct4 T.dep) :
    StructImpDepBoolZero.Pred6 T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      StructImpDepBoolZero.Le4 T (⟨0, 0, Pi.single β 1, 0⟩ : StructImpDepBoolZero T) :=
  ⟨pred52 h rfl (fun β' => ⟨zero_le_one, single_one_ge_zero β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem pred_zero_dep_and (h : WellFormedLeOne T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (h6 : ∃ l, 1 / 2 ≤ ω l) (h8 : 0 ≤ γ) (hγ : γ ≤ m) :
    StructImpDepBoolZero.Pred6 T m (G.ZeroZero2.zero3 T.dep s ω γ) ∧
      StructImpDepBoolZero.Le4 T (G.ZeroZero2.zero3 T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := h6
  obtain ⟨β, rfl⟩ := eq337 h.wellFormed l
  refine ⟨pred52 h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right h8 h.le21
  have := one_le_pow3 h
  exact abs_le_mul_pow2 h (x := γ * s.N) (by nlinarith [s.zero_lt20]) (by linarith)

private theorem pred_imp_dep (h : WellFormedLeOne T s m) {y : BoolZeroEq T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    StructImpDepBoolZero.Pred6 T m (G.ZeroZero2.imp2 T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := eq337 h.wellFormed l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [G.ZeroZero2.imp2]
    split_ifs <;> simp
  · simp [G.ZeroZero2.imp2, hl]
  have hnb : (G.o097893 T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (o097893_dep_le_pow h.wellFormed U).trans (Nat.pow_le_pow_left h.le17 2)
  have hA : (G.o097893 T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.le13 s.zeroLt8.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.le21
  have := mul_nonneg (Nat.cast_nonneg (G.o097893 T.dep U)) s.zeroLt8.le
  have := mul_nonneg hθ₀ s.zero_lt20.le
  exact abs_le_mul_pow2 h (by simp only [G.ZeroZero2.imp2]; linarith)
    (by simp only [G.ZeroZero2.imp2]; nlinarith)

private theorem dep_term_structImp_allAtoms (h : WellFormedLeOne T s m) :
    (G.ZeroZero2.M T.dep s : Term (StructImpDepBoolZero T)).AllAtoms
      (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) := by
  have := one_le_pow3 h
  have hβ (β : G.Struct4 T.dep) : (G.ZeroZero2.atomDepAtom T.dep s β : Term (StructImpDepBoolZero T)).AllAtoms
      (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) :=
    ⟨pred_dep_and_dep h β (abs_le_mul_pow2 h (by linarith [s.zeroLt8])
      (by linarith [h.le13])), pred_zero_single_one h β⟩
  obtain ⟨l⟩ := h.wellFormed.ne
  obtain ⟨β₀, -⟩ := eq337 h.wellFormed l
  unfold G.ZeroZero2.M
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact (Term.foldrInf_allAtoms_iff_allAtoms ..).2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem alg_dep_term_structImp (h : WellFormedLeOne T s m) :
    (G.ZeroZero2.Alg T.dep s : Term (StructImpDepBoolZero T)).AllAtoms
      (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) := by
  have hm := one_le9 h
  obtain ⟨l⟩ := h.wellFormed.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.one12, h.le21, s.ε_pos, s.zero_lt20]
  have := one_le_pow3 h
  refine ⟨dep_term_structImp_allAtoms h, (Term.foldrSup_allAtoms_allAtoms_allAtoms ..).2 ⟨pred_zero_dep_and h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => pred_dep_and_dep h β ?_⟩⟩
  exact abs_le_mul_pow2 h (by nlinarith [s.zeroLt8, s.ε_pos, s.zero_lt20])
    (by linarith [h.le13])

theorem dep_term_structImp_allAtoms_eq_gt_pred (h : WellFormedLeOne T s m) :
    (G.ZeroZero2.M T.dep s : Term (StructImpDepBoolZero T)).AllAtoms
        (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) ∧
      (G.ZeroZero2.Alg T.dep s : Term (StructImpDepBoolZero T)).AllAtoms
        (fun a => StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) :=
  ⟨dep_term_structImp_allAtoms h, alg_dep_term_structImp h⟩

theorem problemZero3 : ProblemZeroZeroWellFormedImpTerm := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.le17
  have hfix (a : StructImpDepBoolZero T) (ha : StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) :
      StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := (dep_term_structImp_allAtoms h).mono hfix
  have hO := (alg_dep_term_structImp h).mono hfix
  refine Term.AllAtoms.aux35 (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | t z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, pred_imp_dep h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | c ω γ =>
    obtain ⟨⟨hω, h6, h8, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (pred_zero_dep_and h hω h6 h8 (hγ.trans hk))⟩, hO⟩

theorem problemZero2 : ProblemZeroZeroWellFormedImpFinset := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : StructImpDepBoolZero T) (ha : StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.Le4 T a) :
      StructImpDepBoolZero.Pred6 T m a ∧ StructImpDepBoolZero.AbsSomeEqGtEq T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨(dep_term_structImp_allAtoms h).mono hfix, pred_imp_dep h hU hθ₀ (hθ.trans (by exact_mod_cast h.le17))
    nofun, .inl rfl⟩, (alg_dep_term_structImp h).mono hfix⟩

end ExplicitBounds2.NSNumAtomsFoldr
