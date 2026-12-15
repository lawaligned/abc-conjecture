import Arithmetic.ExplicitBounds.NSDominates.OfExistsMvPolynomial
import Arithmetic.ExplicitBounds.NSEqAbsNorm.SumInfinitePlaceMultMul
import Arithmetic.ExplicitBounds.NSAlgAlgEq.IsUnitFieldAnd
import Arithmetic.ExplicitBounds.Jet.InclOfDepMemWtLE
import Arithmetic.ExplicitBounds.MemAevalEq

noncomputable section

namespace ExplicitBounds2.NSDominates

open CoreLib CoreLib.JetTheory.Jet NumberField Module _root_.AbcStatement2 Height

private theorem support_finitePlace_log_finite {F φ : Type} [Field F] [NumberField F]
    [Finite φ] (x : φ → F) (hx : ∀ f, x f ≠ 0) (b : FinitePlace F → φ) :
    (Function.support fun w : FinitePlace F ↦ Real.log (w (x (b w)))).Finite := by
  refine (Set.finite_iUnion (f := fun f ↦ Function.mulSupport fun w : FinitePlace F ↦ w (x f))
    fun f ↦ FinitePlace.hasFiniteMulSupport (hx f)).subset fun w hw ↦ Set.mem_iUnion.2 ⟨b w, ?_⟩
  rw [Function.mem_support] at hw
  rw [Function.mem_mulSupport]
  intro h1
  exact hw (by rw [h1, Real.log_one])

theorem subSum_pow_mul_pow {F φ : Type} [Field F] [NumberField F] [Finite φ]
    (x y : φ → F) (hx : ∀ f, x f ≠ 0) (hy : ∀ f, y f ≠ 0) (m k : ℕ) (a : InfinitePlace F → φ)
    (b : FinitePlace F → φ) :
    subSumInfinitePlace (fun f ↦ x f ^ m * y f ^ k) a b = m * subSumInfinitePlace x a b + k * subSumInfinitePlace y a b := by
  have key (r t : ℝ) (hr : r ≠ 0) (ht : t ≠ 0) :
      Real.log (r ^ m * t ^ k) = m * Real.log r + k * Real.log t := by
    rw [Real.log_mul (pow_ne_zero _ hr) (pow_ne_zero _ ht), Real.log_pow, Real.log_pow]
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v) ^ m * y (a v) ^ k)) =
      m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (x (a v))) +
        k * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (y (a v))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (InfinitePlace.pos_iff.2 (hx _)).ne'
      (InfinitePlace.pos_iff.2 (hy _)).ne']
    ring
  have hs (z : φ → F) (c : ℝ) (hz : ∀ f, z f ≠ 0) :
      (Function.support fun w : FinitePlace F ↦ c * Real.log (w (z (b w)))).Finite :=
    (support_finitePlace_log_finite z hz b).subset fun w hw ↦ by
      rw [Function.mem_support] at hw ⊢
      exact right_ne_zero_of_mul hw
  have e2 : ∑ᶠ w : FinitePlace F, Real.log (w (x (b w) ^ m * y (b w) ^ k)) =
      m * ∑ᶠ w : FinitePlace F, Real.log (w (x (b w))) +
        k * ∑ᶠ w : FinitePlace F, Real.log (w (y (b w))) := by
    rw [mul_finsum, mul_finsum, ← finsum_add_distrib (hs x m hx) (hs y k hy)]
    refine finsum_congr fun w ↦ ?_
    rw [map_mul, map_pow, map_pow, key _ _ (FinitePlace.pos_iff.2 (hx _)).ne'
      (FinitePlace.pos_iff.2 (hy _)).ne']
  simp only [subSumInfinitePlace]
  rw [e1, e2]
  ring

theorem existsMv_mul (family : NSAlgAlgEq.Imp6)
    (product : FintypeMvPolynomialIdeal fun _ ↦ True) (γ Φ B : Type) [Finite γ] [Finite Φ] [Finite B]
    (s : ℕ) (𝓜 : NSEq.MvPolynomialFinPolynomial γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (hI : CommRingImpFin 𝓜 I) (hI' : ExistsCommRingImp 𝓜 I) (n k : ℕ) (hn : 0 < n) (C : ℝ) :
    ∃ e : ℕ, ∀ (𝒞 : Set (Fin3 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite →
      FactPrimeLt2 𝓜 I 𝒞 l D n k p₀ →
      ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
        ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
          ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
            (a : InfinitePlace F → Fin3 Φ B s) (b : FinitePlace F → Fin3 Φ B s),
            1 + Real.log |(discr F : ℝ)| ≤ ρ * J → MemAevalEq I c →
            (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
            (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) →
            field3 c t 𝓜.dl ≠ 0 → field8 c t ϑ 𝓜.W = 0 →
            (∀ f, field3 c t 𝓜.dl * v f = field8 c t ϑ (𝓜.el f)) →
            (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower2 𝓜 v u i) ≤ 1) →
            (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower2 𝓜 v u i) ≤ 1) →
            d * J ≤ subSumInfinitePlace (fun κ : Fin3 Φ B s ↦ κ.mul2 𝓜 l D v u) a b →
            ExistsMvPolynomialNeZeroAnd e (r * J) t := by
  have := Fintype.ofFinite γ
  have := Fintype.ofFinite Φ
  have := Fintype.ofFinite B
  obtain ⟨D', hD'⟩ := family γ Φ B s 𝓜 I hI hI' n hn
  set powerOf : ℕ := ⌈(D' : ℝ) * Fintype.card Φ * max C 0⌉₊ + 1 with h6
  obtain ⟨e, he⟩ := hD' k powerOf
  refine ⟨e, fun 𝒞 l D p₀ d C' h𝒞 f3 r hr ↦ ?_⟩
  have : Fintype 𝒞 := h𝒞.fintype
  obtain ⟨𝒜, x2, formHeight2, x3⟩ :=
    of_exists_mvPolynomial γ Φ B s 𝓜 𝒞 (fun f ↦ { f.1 with N := powerOf * f.1.N }) (powerOf * l) (powerOf * D + D')
  have f4 : 𝒜.FactPrimeLtImpWittVector I n (max e p₀) e := by
    intro p _ hp c hc
    obtain ⟨Q₀, x4, x5, hR₀⟩ := f3 p (lt_of_le_of_lt (le_max_right _ _) hp) c hc
    obtain ⟨m, Q, A, h, hh, x6, x7, hA⟩ :=
      he p (lt_of_le_of_lt (le_max_left _ _) hp) c hc Q₀ x4 x5
    have hR (i : Fin m) (f : 𝒞) : ∃ R, R ∈ wtLE p _ _ 1 e ∧
        Fin3.Covec 𝓜 { f.1 with N := powerOf * f.1.N } (powerOf * l) (powerOf * D + D') p n c (Q i) R := by
      obtain ⟨R₀, h8, x8⟩ := hR₀ f.1 f.2
      exact (hA i).2 f.1 l D R₀ h8 x8
    choose R x9 x10 using hR
    refine ⟨m, Q, A, R, h, hh, x6, x7, fun i ↦ ⟨Jet.mem_wtLE_dep3 (hA i).1 ?_,
      fun f ↦ ⟨Jet.mem_wtLE_dep3 (x9 i f) ?_,
        formHeight2 p n c f (Q i) (R i f) (x10 i f)⟩⟩⟩ <;>
      exact Nat.cast_le.2 (le_max_left _ _)
  obtain ⟨ρ, hρ, h9⟩ := product γ (Fin s) Bool (TowerConstants2 Φ s) 𝒞 𝒜 I n (max e p₀) e d trivial hn
    (x2 I hI) f4 1 one_pos (max (max C C') 0) r hr
  refine ⟨ρ, hρ, ?_⟩
  intro F _ _ hd J c t ϑ v u a b hdisc hc hcg h10 fn94 hu hdl hW x11 ha hb horder
  have tendstoAtTop : 0 ≤ J := by
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero (K := F))
    have h2 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg h1
    have h3 : 0 < ρ * J := by linarith
    exact (pos_of_mul_pos_right h3 hρ.le).le
  have h11 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  obtain ⟨-, hinv, h14, -, -⟩ := hI F c t ϑ v hc (isUnit_iff_ne_zero.2 hdl) hW x11
  have x12 (g : Φ) : v g ≠ 0 := fun h0 ↦ by
    have h1 := hinv g
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have x13 (κ : Fin3 Φ B s) (l₀ D₀ : ℕ) : κ.mul2 𝓜 l₀ D₀ v u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (x12 _)) (pow_ne_zero _ (x12 _))) (Units.ne_zero _)
  obtain ⟨hD0, x14, hz, hβ⟩ := x3 F c t ϑ v u hdl hW x11
  have hle (x : ℝ) (hx : x ≤ max (max C C') 0) : x * J ≤ max (max C C') 0 * J :=
    mul_le_mul_of_nonneg_right hx tendstoAtTop
  let a' : InfinitePlace F → 𝒞 := fun w ↦ ⟨a w, (ha w).1⟩
  let b' : FinitePlace F → 𝒞 := fun w ↦ ⟨b w, (hb w).1⟩
  have h15 : (fun f : 𝒞 ↦ field8 c (Sum.elim t fun j ↦ (u j : F)) ϑ (𝒜.β f) /
      field3 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) =
      fun f : 𝒞 ↦ f.1.mul2 𝓜 l D v u ^ powerOf * v f.1.top ^ D' := by
    funext f
    rw [hβ f]
    simp only [Fin3.mul2, Units.val_pow_eq_pow_val]
    ring
  have hsum := subSum_pow_mul_pow (fun f : 𝒞 ↦ f.1.mul2 𝓜 l D v u) (fun f : 𝒞 ↦ v f.1.top)
    (fun f ↦ x13 _ _ _) (fun f ↦ x12 _) powerOf D' a' b'
  have hS : subSumInfinitePlace (fun f : 𝒞 ↦ f.1.mul2 𝓜 l D v u) a' b' =
      subSumInfinitePlace (fun κ : Fin3 Φ B s ↦ κ.mul2 𝓜 l D v u) a b := rfl
  have hT : -(∑ g, logHeight₁ (v g)) ≤ subSumInfinitePlace (fun f : 𝒞 ↦ v f.1.top) a' b' := by
    have := NSEqAbsNorm.sum_infinitePlace_mult_mul2 v x12 (fun w ↦ (a w).top) (fun w ↦ (b w).top)
    change -(∑ g, logHeight₁ (v g)) ≤ -(∑ w : InfinitePlace F, (w.mult : ℝ) *
      Real.log (w (v (a w).top)) + ∑ᶠ w : FinitePlace F, Real.log (w (v (b w).top)))
    linarith
  have hH : ∑ g, logHeight₁ (v g) ≤ Fintype.card Φ * (d * (max C 0 * J)) := by
    have hg (g : Φ) : logHeight₁ (v g) ≤ d * (max C 0 * J) := by
      have h1 := fn94 g
      rw [AbcStatement2.ht, hd, div_le_iff₀ h11] at h1
      have h2 : C * J ≤ max C 0 * J := mul_le_mul_of_nonneg_right (le_max_left _ _) tendstoAtTop
      calc logHeight₁ (v g) ≤ C * J * d := h1
        _ ≤ max C 0 * J * d := mul_le_mul_of_nonneg_right h2 h11.le
        _ = d * (max C 0 * J) := by ring
    calc ∑ g, logHeight₁ (v g) ≤ ∑ _g : Φ, (d : ℝ) * (max C 0 * J) :=
          Finset.sum_le_sum fun g _ ↦ hg g
      _ = Fintype.card Φ * (d * (max C 0 * J)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h16 : (D' : ℝ) * Fintype.card Φ * max C 0 + 1 ≤ powerOf := by
    rw [h6]; push_cast; linarith [Nat.le_ceil ((D' : ℝ) * Fintype.card Φ * max C 0)]
  have h17 : 1 * J ≤ subSumInfinitePlace (fun f : 𝒞 ↦ field8 c (Sum.elim t fun j ↦ (u j : F)) ϑ
      (𝒜.β f) / field3 c (Sum.elim t fun j ↦ (u j : F)) 𝒜.D) a' b' := by
    rw [h15, hsum, hS]
    have h18 : 0 ≤ (d : ℝ) * J := mul_nonneg h11.le tendstoAtTop
    have h1 : (powerOf : ℝ) * (d * J) ≤
        powerOf * subSumInfinitePlace (fun κ : Fin3 Φ B s ↦ κ.mul2 𝓜 l D v u) a b :=
      mul_le_mul_of_nonneg_left horder (Nat.cast_nonneg _)
    have h2 : (D' : ℝ) * -(∑ g, logHeight₁ (v g)) ≤ D' * subSumInfinitePlace (fun f : 𝒞 ↦ v f.1.top) a' b' :=
      mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
    have h3 : (D' : ℝ) * ∑ g, logHeight₁ (v g) ≤ D' * (Fintype.card Φ * (d * (max C 0 * J))) :=
      mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
    have h4 : ((D' : ℝ) * Fintype.card Φ * max C 0 + 1) * (d * J) ≤ powerOf * (d * J) :=
      mul_le_mul_of_nonneg_right h16 h18
    have h19 : (1 : ℝ) ≤ d := by exact_mod_cast (show 0 < d by exact_mod_cast h11)
    have h5 : J ≤ d * J := le_mul_of_one_le_left tendstoAtTop h19
    linarith
  exact h9 F hd J c (Sum.elim t fun j ↦ (u j : F)) ϑ a' b' hdisc hc hcg
    (fun i ↦ match i with
      | .inl i => by
        change ht (t i) ≤ _
        rw [← h14 i]
        exact (fn94 _).trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))
      | .inr j => (hu j).trans (hle _ ((le_max_right C C').trans (le_max_left _ 0))))
    (h10.trans (hle _ ((le_max_left C C').trans (le_max_left _ 0)))) hD0 x14
    (fun f h0 ↦ x13 _ _ _ (by rw [← hβ f, h0, zero_div]))
    (fun w i ↦ by rw [hz (b' w) i]; exact (hb w).2 i)
    (fun w i ↦ by rw [hz (a' w) i]; exact (ha w).2 i) h17

end ExplicitBounds2.NSDominates

end
