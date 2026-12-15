import Arithmetic.AuxPoly.AevalEqGtMapAevalEq
import Arithmetic.AuxPoly.SpanRangeEq
import Arithmetic.AuxPoly.ISupImpWeight

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.AuxPoly

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem memSupport_add {p q : MvPolynomial φ S} {y : ℕ} (hp : MemSupportWeight u p y) (hq : MemSupportWeight u q y) :
    MemSupportWeight u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem memSupport_mul_add {p q : MvPolynomial φ S} {y y' : ℕ} (hp : MemSupportWeight u p y) (hq : MemSupportWeight u q y') :
    MemSupportWeight u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem memSupport2 {p : MvPolynomial φ S} {y y' : ℕ} (hp : MemSupportWeight u p y) (h : y ≤ y') :
    MemSupportWeight u p y' :=
  fun b hb => (hp b hb).trans h

private theorem memSupport_mvPolynomial_zero (c : S) : MemSupportWeight u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem memSupport_pow_mul {p : MvPolynomial φ S} {y : ℕ} (hp : MemSupportWeight u p y) (n : ℕ) :
    MemSupportWeight u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using memSupport_mvPolynomial_zero u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using memSupport_mul_add u ih hp

private theorem memSupport_mvPolynomial (v : φ) : MemSupportWeight u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem memSupport_sum_mem {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, MemSupportWeight u (p i) y) : MemSupportWeight u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact memSupport_add u (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem memSupport_pow_sub_pow (v : φ) (fn94 : 0 < u v) {q : MvPolynomial φ S}
    (hq : MemSupportWeight u (q - X v) (u v - 1)) (a : ℕ) : MemSupportWeight u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine memSupport_sum_mem u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := memSupport_mul_add u (memSupport_mul_add u (memSupport_pow_mul u hq (m + 1)) (memSupport_pow_mul u (memSupport_mvPolynomial u v) (m + 1 + k - (m + 1))))
    (by simpa using memSupport_mvPolynomial_zero u ((m + 1 + k).choose (m + 1) : S))
  refine memSupport2 u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem one_pow_add_one_le_pow (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have h9 : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have h10 : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (h9 ht)))
    have h11 : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right h10))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right h11))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def mapAlgHomCAlgHomComp (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp f3

private def eval₂AlgHomMapAlgEq (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (mapAlgHomCAlgHomComp f3) (C Polynomial.X) fun _ => Commute.all _ _

private def mulLeftCompMapAlg (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((mapAlgHomCAlgHomComp f3).restrictScalars K).toLinearMap

private def spanMapSet (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (mulLeftCompMapAlg f3) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem mapAlg_eq_map (q : MvPolynomial φ L) : mapAlgHomCAlgHomComp f3 q = MvPolynomial.map Polynomial.C (f3 q) := rfl

private theorem eval₂AlgHomMapAlgEq_eq_mapAlg (q : MvPolynomial φ L) : eval₂AlgHomMapAlgEq f3 (Polynomial.C q) = mapAlgHomCAlgHomComp f3 q := by
  simp [eval₂AlgHomMapAlgEq]

private theorem eval₂AlgHomMapAlgEq_monomial_one_eq (q : MvPolynomial φ L) :
    eval₂AlgHomMapAlgEq f3 (Polynomial.monomial 1 q) = C Polynomial.X * mapAlgHomCAlgHomComp f3 q := by
  simp [eval₂AlgHomMapAlgEq, mul_comm]

private theorem mul_mapAlg_mem_spanMap {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * mapAlgHomCAlgHomComp f3 q ∈ spanMapSet f3 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem spanMap {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (spanMapSet f3 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (mulLeftCompMapAlg f3)
  refine ⟨S, ?_⟩
  rw [spanMapSet, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem mvPolynomial_polynomial_mvPolynomial_mem {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ iSupImpWeight w g (spanMapSet f3 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, MemSupportWeight w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * mapAlgHomCAlgHomComp f3 q ∈ iSupImpWeight w g (spanMapSet f3 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (iSup_le_iSup _ _ _ (Nat.le_add_right _ _) hy)
          (iSup_le_iSup _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (f3 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * mapAlgHomCAlgHomComp f3 (c • q) = mapAlgHomCAlgHomComp f3 c * (C Polynomial.X * mapAlgHomCAlgHomComp f3 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact iSup_mul_iSup_le _ _ _ _ _ (Submodule.mul_mem_mul (map_mem_iSup _ _ _ hy') hy) }
  have h9 : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, le_iSup2 _ _ _ (mul_mapAlg_mem_spanMap f3 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := h9 (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem eval₂AlgHomMapAlgEq_pow_eq_pow (v : φ) : eval₂AlgHomMapAlgEq f3 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (f3 (X v) ^ a v - X v ^ a v) := by
  rw [eval₂AlgHomMapAlgEq_eq_mapAlg, mapAlg_eq_map]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem spanRange_le_iSup_spanMap (h6 : ∀ v, a v * w v = g) (hlead : ∀ v, MemSupportWeight w (f3 (X v) - X v) (w v - 1)) :
    spanRangeEq U a ≤ ((iSupImpWeight w g (spanMapSet f3 U) g).restrictScalars K).comap ((eval₂AlgHomMapAlgEq f3).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [eval₂AlgHomMapAlgEq_eq_mapAlg, mapAlg_eq_map, map_pow]
    refine map_mem_iSup _ _ _ ?_
    have hw : MemSupportWeight w (f3 (X v)) (w v) := by
      have := memSupport_add w (memSupport2 _ (hlead v) (Nat.sub_le _ _)) (memSupport_mvPolynomial w v)
      simpa using this
    have := memSupport_pow_mul w hw (a v)
    rwa [h6 v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [eval₂AlgHomMapAlgEq_monomial_one_eq]
    exact le_iSup2 _ _ _ (mul_mapAlg_mem_spanMap f3 hx)

private theorem span_spanRange_set_polynomial (h6 : ∀ v, a v * w v = g) (hlead : ∀ v, MemSupportWeight w (f3 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((iSupImpWeight w g (spanMapSet f3 U) (n * g)).restrictScalars L).comap (eval₂AlgHomMapAlgEq f3).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_one, zero_mul]
    simpa using map_mem_iSup w g (spanMapSet f3 U) (memSupport_mvPolynomial_zero w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : eval₂AlgHomMapAlgEq f3 y ∈ iSupImpWeight w g (spanMapSet f3 U) g :=
      (Submodule.span_le (p := ((iSupImpWeight w g (spanMapSet f3 U) g).restrictScalars L).comap (eval₂AlgHomMapAlgEq f3).toLinearMap)).2
        (fun z hz => by
          have := spanRange_le_iSup_spanMap f3 w g a h6 hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_mul]
    rw [add_mul, one_mul]
    exact iSup_mul_iSup_le _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (f3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem memSupport_pow_sub_pow_sub_one (hg : 0 < g) (h6 : ∀ v, a v * w v = g)
    (hlead : ∀ v, MemSupportWeight w (f3 (X v) - X v) (w v - 1)) (v : φ) :
    MemSupportWeight w (f3 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by have := h6 v; rw [h, mul_zero] at this; omega
  have := memSupport_pow_sub_pow w v hw (hlead v) (a v)
  rwa [h6 v] at this

private theorem span_spanRange_set_polynomial_mvPolynomial_pow (hg : 0 < g) (h6 : ∀ v, a v * w v = g)
    (hlead : ∀ v, MemSupportWeight w (f3 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * mapAlgHomCAlgHomComp f3 f₀ ∈ I)
    (h8 : ∀ v, X v ^ a v + C Polynomial.X * mapAlgHomCAlgHomComp f3 (h v) ∈ I) :
    Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ iSupImpWeight w g (spanMapSet f3 U) ((s + 1) * g - 1)).restrictScalars L).comap
        (eval₂AlgHomMapAlgEq f3).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ iSupImpWeight w g (spanMapSet f3 U) (g - 1)).restrictScalars L).comap (eval₂AlgHomMapAlgEq f3).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [eval₂AlgHomMapAlgEq_monomial_one_eq]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [map_add, eval₂AlgHomMapAlgEq_pow_eq_pow, eval₂AlgHomMapAlgEq_monomial_one_eq]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (f3 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * mapAlgHomCAlgHomComp f3 (h v) = (X v ^ a v + C Polynomial.X * mapAlgHomCAlgHomComp f3 (h v)) +
          MvPolynomial.map Polynomial.C (f3 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (h8 v)
        (map_mem_iSup _ _ _ (memSupport_pow_sub_pow_sub_one f3 w g a hg h6 hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := span_spanRange_set_polynomial f3 w g a h6 hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, h9⟩ := Submodule.mem_sup.1 hx'
    rw [← h9, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine iSup_le_iSup _ _ _ ?_ (iSup_mul_iSup_le _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := span_spanRange_set_polynomial f3 w g a h6 hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (iSup_le_iSup _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem span_mvPolynomial_range_eq (hg : 0 < g) (h6 : ∀ v, a v * w v = g)
    (hlead : ∀ v, MemSupportWeight w (f3 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * mapAlgHomCAlgHomComp f3 f₀ ∈ I)
    (h8 : ∀ v, X v ^ a v + C Polynomial.X * mapAlgHomCAlgHomComp f3 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ spanMapSet f3 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ iSupImpWeight w g (spanMapSet f3 U) ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) := Submodule.span _
    ((Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L)))).map (eval₂AlgHomMapAlgEq f3).toLinearMap : Set _)
  have h9 : ∀ y ∈ Submodule.span L (spanRangeEq U a : Set (Polynomial (MvPolynomial φ L))), eval₂AlgHomMapAlgEq f3 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have h10 : ∀ n, T ^ n ≤ iSupImpWeight w g (spanMapSet f3 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_spanRange_set_polynomial f3 w g a h6 hlead n hy
  have h11 : Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ spanMapSet f3 U ≤
      T ⊔ iSupImpWeight w g (spanMapSet f3 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) = eval₂AlgHomMapAlgEq f3 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (f3 (X v) ^ a v - X v ^ a v) := by
        rw [eval₂AlgHomMapAlgEq_pow_eq_pow]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (h9 _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (map_mem_iSup _ _ _ (memSupport_pow_sub_pow_sub_one f3 w g a hg h6 hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : mulLeftCompMapAlg (K := K) f3 q = eval₂AlgHomMapAlgEq f3 (Polynomial.monomial 1 q) := by
        rw [eval₂AlgHomMapAlgEq_monomial_one_eq]; rfl
      rw [e]
      exact h9 _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have h14 : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ iSupImpWeight w g (spanMapSet f3 U) ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_spanRange_set_polynomial_mvPolynomial_pow f3 w g a hg h6 hlead f₀ h s hs I hI0 h8 hy
  calc _ ≤ (T ⊔ iSupImpWeight w g (spanMapSet f3 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' h11 _
    _ ≤ T ^ (s + 1) ⊔ iSupImpWeight w g (spanMapSet f3 U) ((s + 1) * g - 1) :=
      one_pow_add_one_le_pow T _ g hg (iSup_mul_iSup_le _ _ _) (iSup_le_iSup _ _ _) h10 s
    _ ≤ _ := sup_le h14 le_sup_right

end Power

theorem fieldFintype4 : FieldFintypeImpPredImpFintypeField := by
  intro x2 hnorm σ φ K _ _ _ _ w f τ U a γ g h9
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) h9.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := h9.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := mem_and_span_spanRange (K := K) (L := FractionRingMvPolynomialDiv f K) x2 hnorm
    (U.map (aevalEqGtMemRange f).toLinearMap) (h9.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh h10 using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs h10
  have hlift : ∀ Q, mapMapRingHomAevalEq f (fn128 τ Q) = C Polynomial.X * mapAlgHomCAlgHomComp (aevalEqGtMapAevalEq f τ) (aevalEqGtMemRange f Q) := by
    intro Q
    rw [mapAlg_eq_map, aevalEq_eq_map_aevalEq f τ h9.shift.base]
    simp only [mapMapRingHomAevalEq, fn128, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (aevalEqGtMemRange f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (aevalEqGtMemRange f (K := K)).toRingHom from RingHom.ext fun x => Polynomial.map_C _]
  have hlead : ∀ v, MemSupportWeight (w ∘ f) (aevalEqGtMapAevalEq f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : aevalEqGtMapAevalEq f τ (X v) - X v = MvPolynomial.map (aevalEqGtMemRange f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [aevalEqGtMapAevalEq, map_sub]
    rw [h1] at hβ
    have := h9.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have h11 : Ideal.span ((U.map (aevalEqGtMemRange f).toLinearMap : Submodule K (MvPolynomial φ (FractionRingMvPolynomialDiv f K))) :
      Set (MvPolynomial φ (FractionRingMvPolynomialDiv f K))) = ⊤ := by
    obtain ⟨R, hR, x3, hRs⟩ := h9.fn58
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_aevalEq f x3 hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (fn128 τ f₀) (Set.range fun v => X v ^ a v + fn128 τ (h v))
  have hI0 : C Polynomial.X * mapAlgHomCAlgHomComp (aevalEqGtMapAevalEq f τ) (aevalEqGtMemRange f f₀) ∈ Ideal.span (mapMapRingHomAevalEq f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have h8 : ∀ v, X v ^ a v + C Polynomial.X * mapAlgHomCAlgHomComp (aevalEqGtMapAevalEq f τ) (h₁ v) ∈ Ideal.span (mapMapRingHomAevalEq f '' G) := by
    intro v
    rw [← h10 v, ← hlift]
    have e : mapMapRingHomAevalEq f (X v ^ a v + fn128 τ (h v)) = X v ^ a v + mapMapRingHomAevalEq f (fn128 τ (h v)) := by
      simp [mapMapRingHomAevalEq]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := monic_and_mvPolynomial_mem (w ∘ f) g _ a s _ hg h9.box
    (spanMap (aevalEqGtMapAevalEq f τ) (h9.fg.map _))
    (span_mvPolynomial_range_eq (aevalEqGtMapAevalEq f τ) (w ∘ f) g a hg h9.box hlead _ h₁ s hs _ hI0 h8)
    (mvPolynomial_polynomial_mvPolynomial_mem (aevalEqGtMapAevalEq f τ) (w ∘ f) g h11)
  obtain ⟨M, h14, hMs, hMI⟩ := leadingCoeff_ne_zero_and f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, h14, hMs, hMI⟩

end Arithmetic2.AuxPoly
