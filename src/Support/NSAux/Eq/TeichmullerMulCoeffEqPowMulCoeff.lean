module
public import Support.NSAux.EqCarrierEqAbsMem

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

namespace Eq2
variable {p : ℕ} [Fact p.Prime]

def eqGtPowMulCoeff {S : Type*} [CommRing S] (x : S) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => x ^ p ^ j * a.coeff j

theorem map_eqGt_eq_eqGt_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : R)
    (a : WittVector p R) : WittVector.map f (eqGtPowMulCoeff x a) = eqGtPowMulCoeff (f x) (WittVector.map f a) := by
  ext j; simp [eqGtPowMulCoeff, WittVector.map_coeff]

theorem teichmuller_mul_eq_eqGt2 {σ : Type*} (x : MvPolynomial σ ℚ) (a : WittVector p (MvPolynomial σ ℚ)) :
    WittVector.teichmuller p x * a = eqGtPowMulCoeff x a := by
  apply (WittVector.ghostMap.bijective_of_invertible p (MvPolynomial σ ℚ)).1
  rw [map_mul]
  ext1 n
  simp only [Pi.mul_apply, WittVector.ghostMap_apply, WittVector.ghostComponent_teichmuller]
  simp only [WittVector.ghostComponent_apply, aeval_wittPolynomial, eqGtPowMulCoeff, WittVector.coeff_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have e : (x ^ p ^ i) ^ p ^ (n - i) = x ^ p ^ n := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hi']
  rw [mul_pow, e]; ring

theorem teichmuller_mul_eq_eqGt3 {σ : Type*} (x : MvPolynomial σ ℤ) (a : WittVector p (MvPolynomial σ ℤ)) :
    WittVector.teichmuller p x * a = eqGtPowMulCoeff x a := by
  refine WittVector.map_injective (MvPolynomial.map (Int.castRingHom ℚ))
    (MvPolynomial.map_injective _ Int.cast_injective) ?_
  rw [map_mul, WittVector.map_teichmuller, map_eqGt_eq_eqGt_map, teichmuller_mul_eq_eqGt2]

theorem teichmuller_mul_eq_eqGt {S : Type*} [CommRing S] (x : S) (a : WittVector p S) :
    WittVector.teichmuller p x * a = eqGtPowMulCoeff x a := by
  let f : MvPolynomial (Option ℕ) ℤ →+* S :=
    MvPolynomial.eval₂Hom (Int.castRingHom S) fun o => o.elim x a.coeff
  have hx : f (X none) = x := by simp [f]
  have ha : WittVector.map f (WittVector.mk p fun i => (X (some i) : MvPolynomial (Option ℕ) ℤ)) = a := by
    ext i; simp [f, WittVector.map_coeff]
  have := congrArg (WittVector.map f)
    (teichmuller_mul_eq_eqGt3 (p := p) (X none : MvPolynomial (Option ℕ) ℤ) (WittVector.mk p fun i => X (some i)))
  rwa [map_mul, WittVector.map_teichmuller, map_eqGt_eq_eqGt_map, hx, ha] at this

end Eq2

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : RFiltration S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem teichmuller_mul_coeff_eq_pow_mul_coeff (x : S) (a : WittVector p S) (j : ℕ) :
    (WittVector.teichmuller p x * a).coeff j = x ^ p ^ j * a.coeff j := by
  rw [Eq2.teichmuller_mul_eq_eqGt]; simp [Eq2.eqGtPowMulCoeff]

namespace Eq2
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

def carrierEqAbs2 (Φ : RFiltration S) : Subring (LaurentPolynomial S) where
  carrier := {f | ∀ x, f.coeff x ∈ Φ.F x}
  mul_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
    refine AddSubgroup.sum_mem _ fun h _ => ?_
    have := Φ.mul (hf h) (hg (-h + x))
    rwa [add_neg_cancel_left] at this
  one_mem' x := by
    have e : (1 : LaurentPolynomial S) = AddMonoidAlgebra.single 0 1 := rfl
    rw [e, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; exact Φ.one
    · exact zero_mem _
  add_mem' {f g} hf hg x := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hf x) (hg x)
  zero_mem' x := by simp
  neg_mem' {f} hf x := by
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]; exact neg_mem (hf x)

theorem single_mem_carrierEq_iff {Φ : RFiltration S} (x : ℤ) (s : S) :
    AddMonoidAlgebra.single x s ∈ carrierEqAbs2 Φ ↔ s ∈ Φ.F x := by
  constructor
  · intro h; have := h x
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this
  · intro h y
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with e
    · subst e; exact h
    · exact zero_mem _

def mapSubtypeRange (A : Subring S) : Subring (WittVector p S) := (WittVector.map A.subtype).range

theorem mem_mapSubtype_iff_coeff {A : Subring S} {w : WittVector p S} : w ∈ mapSubtypeRange A ↔ ∀ j, w.coeff j ∈ A := by
  constructor
  · rintro ⟨v, rfl⟩ j; rw [WittVector.map_coeff]; exact (v.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨w.coeff j, h j⟩, ?_⟩
    ext j; simp [WittVector.map_coeff]

def pdeg (γ : ℤ) (c : WittVector p S) : WittVector p (LaurentPolynomial S) :=
  WittVector.teichmuller p (LaurentPolynomial.T γ) * WittVector.map LaurentPolynomial.C c

theorem pdeg_mem_mapSubtype_carrierEq {Φ : RFiltration S} {γ : ℤ} {c : WittVector p S} :
    pdeg γ c ∈ mapSubtypeRange (carrierEqAbs2 Φ) ↔ ∀ j, c.coeff j ∈ Φ.F (γ * (p : ℤ) ^ j) := by
  rw [mem_mapSubtype_iff_coeff]
  refine forall_congr' fun j => ?_
  rw [pdeg, teichmuller_mul_coeff_eq_pow_mul_coeff, WittVector.map_coeff, LaurentPolynomial.T_pow, mul_comm,
    ← LaurentPolynomial.single_eq_C_mul_T, single_mem_carrierEq_iff]
  have e : ((p ^ j : ℕ) : ℤ) * γ = γ * (p : ℤ) ^ j := by push_cast; ring
  rw [e]

theorem pdeg_add_eq_pdeg_add_pdeg (γ : ℤ) (c d : WittVector p S) : pdeg γ (c + d) = pdeg γ c + pdeg γ d := by
  simp [pdeg, mul_add]

theorem pdeg_sub_eq_sub (γ : ℤ) (c : WittVector p S) : pdeg γ (-c) = -pdeg γ c := by
  rw [pdeg, pdeg, map_neg, mul_neg]

theorem pdeg_add_mul_eq (γ δ : ℤ) (c d : WittVector p S) : pdeg (γ + δ) (c * d) = pdeg γ c * pdeg δ d := by
  simp only [pdeg, map_mul, LaurentPolynomial.T_add]; ring

def translate (m : ℕ) (a : WittVector p S) : WittVector p S :=
  WittVector.mk p fun j => if j ≤ m then a.coeff j else 0

theorem translate_coeff_eq_coeff {m j : ℕ} (a : WittVector p S) (h : j ≤ m) : (translate m a).coeff j = a.coeff j := by
  simp [translate, h]

theorem pdeg_pdeg_mem {Φ : RFiltration S} {γ : ℤ} {m : ℕ} {a : WittVector p S} (h : LeCoeffMemMulPow Φ γ m a) :
    pdeg γ (translate m a) ∈ mapSubtypeRange (carrierEqAbs2 Φ) := by
  rw [pdeg_mem_mapSubtype_carrierEq]; intro j
  simp only [translate, WittVector.coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact zero_mem _

theorem leCoeff3 {Φ : RFiltration S} {γ : ℤ} {m : ℕ} {c a : WittVector p S} (h : pdeg γ c ∈ mapSubtypeRange (carrierEqAbs2 Φ))
    (e : ∀ j ≤ m, a.coeff j = c.coeff j) : LeCoeffMemMulPow Φ γ m a := fun j hj => by
  rw [e j hj]; exact pdeg_mem_mapSubtype_carrierEq.1 h j

end Eq2

open Eq2

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : RFiltration S} {γ δ : ℤ} {m : ℕ}
  {a b : WittVector p S}

theorem truncate_eq_truncate_iff_lt_coeff_eq : WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b ↔
    ∀ j ≤ m, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, by omega⟩) h
    simpa [TruncatedWittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact h i (by omega)

namespace Eq2
theorem eq_one9 {m : ℕ} {a b : WittVector p S} (h : ∀ j ≤ m, a.coeff j = b.coeff j) :
    WittVector.truncate (m + 1) a = WittVector.truncate (m + 1) b := truncate_eq_truncate_iff_lt_coeff_eq.2 h
theorem truncate_add_one_translate (m : ℕ) (a : WittVector p S) :
    WittVector.truncate (m + 1) (translate m a) = WittVector.truncate (m + 1) a :=
  eq_one9 fun j hj => translate_coeff_eq_coeff a hj
end Eq2

set_option linter.unusedSectionVars false
theorem LeCoeffMemMulPow.trivObj : LeCoeffMemMulPow Φ γ m (0 : WittVector p S) := fun j _ => by
  rw [WittVector.zero_coeff]; exact zero_mem _

theorem LeCoeffMemMulPow.one_one : LeCoeffMemMulPow Φ 0 m (1 : WittVector p S) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.one_coeff_zero]; simpa using Φ.one
  · rw [WittVector.one_coeff_eq_of_pos _ _ _ hj]; exact zero_mem _

theorem LeCoeffMemMulPow.aux409 (ha : LeCoeffMemMulPow Φ γ m a) (e : γ = δ) : LeCoeffMemMulPow Φ δ m a := e ▸ ha

theorem LeCoeffMemMulPow.add (ha : LeCoeffMemMulPow Φ γ m a) (hb : LeCoeffMemMulPow Φ γ m b) : LeCoeffMemMulPow Φ γ m (a + b) := by
  refine leCoeff3 (c := translate m a + translate m b) ?_ ?_
  · rw [pdeg_add_eq_pdeg_add_pdeg]; exact add_mem (pdeg_pdeg_mem ha) (pdeg_pdeg_mem hb)
  · refine truncate_eq_truncate_iff_lt_coeff_eq.1 ?_
    rw [map_add, map_add, truncate_add_one_translate, truncate_add_one_translate]

theorem LeCoeffMemMulPow.sub6 (ha : LeCoeffMemMulPow Φ γ m a) : LeCoeffMemMulPow Φ γ m (-a) := by
  refine leCoeff3 (c := -translate m a) ?_ ?_
  · rw [pdeg_sub_eq_sub]; exact neg_mem (pdeg_pdeg_mem ha)
  · refine truncate_eq_truncate_iff_lt_coeff_eq.1 ?_
    rw [map_neg, map_neg, truncate_add_one_translate]

theorem LeCoeffMemMulPow.mul (ha : LeCoeffMemMulPow Φ γ m a) (hb : LeCoeffMemMulPow Φ δ m b) : LeCoeffMemMulPow Φ (γ + δ) m (a * b) := by
  refine leCoeff3 (c := translate m a * translate m b) ?_ ?_
  · rw [pdeg_add_mul_eq]; exact mul_mem (pdeg_pdeg_mem ha) (pdeg_pdeg_mem hb)
  · refine truncate_eq_truncate_iff_lt_coeff_eq.1 ?_
    rw [map_mul, map_mul, truncate_add_one_translate, truncate_add_one_translate]

theorem LeCoeffMemMulPow.pow (ha : LeCoeffMemMulPow Φ γ m a) (r : ℕ) : LeCoeffMemMulPow Φ (r * γ) m (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact LeCoeffMemMulPow.one_one.aux409 (by simp)
  | succ r ih => rw [pow_succ]; exact (ih.mul ha).aux409 (by push_cast; ring)

theorem LeCoeffMemMulPow.aux16 {ι : Type*} {t : Finset ι} {c : ι → WittVector p S} (h : ∀ i ∈ t, LeCoeffMemMulPow Φ γ m (c i)) :
    LeCoeffMemMulPow Φ γ m (∑ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact LeCoeffMemMulPow.trivObj
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem LeCoeffMemMulPow.leCoeff_teichmuller {x : S} (hx : x ∈ Φ.F γ) : LeCoeffMemMulPow Φ γ m (WittVector.teichmuller p x) := fun j _ => by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [WittVector.teichmuller_coeff_zero]; simpa using hx
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj]; exact zero_mem _

theorem LeCoeffMemMulPow.mono (hm : Monotone Φ.F) (ha : LeCoeffMemMulPow Φ γ m a) (h : γ ≤ δ) : LeCoeffMemMulPow Φ δ m a :=
  fun j hj => hm (mul_le_mul_of_nonneg_right h (by positivity)) (ha j hj)

theorem LeCoeffMemMulPow.fn274 {k : Type*} [CommRing k] [Algebra k S] (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0)
    (c : WittVector p k) : LeCoeffMemMulPow Φ 0 m (fn274 p k S c) := fun j _ => by
  rw [NSAux32.fn274, WittVector.map_coeff, zero_mul]; exact hk _

theorem LeCoeffMemMulPow.actOn {n : ℕ} {k : Type*} [CommRing k] [Algebra k S]
    (hk : ∀ c : k, algebraMap k S c ∈ Φ.F 0) (B : Matrix (Fin n) (Fin n) (WittVector p k))
    {z : Fin n → WittVector p S} (hz : ∀ i, LeCoeffMemMulPow Φ γ m (z i)) (i : Fin n) :
    LeCoeffMemMulPow Φ γ m (actOn B z i) := by
  simp only [NSAux32.actOn, Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact LeCoeffMemMulPow.aux16 fun l _ => ((LeCoeffMemMulPow.fn274 hk (B i l)).mul (hz l)).aux409 (zero_add γ)

namespace Eq2
theorem lt_add_coeff_eq {x y : WittVector p S} {j : ℕ} (hx : ∀ l < j, x.coeff l = 0)
    (hy : ∀ l < j, y.coeff l = 0) :
    (∀ l < j, (x + y).coeff l = 0) ∧ (x + y).coeff j = x.coeff j + y.coeff j := by
  obtain ⟨u, rfl⟩ : ∃ u, x = WittVector.verschiebung^[j] u := ⟨_, WittVector.eq_iterate_verschiebung hx⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = WittVector.verschiebung^[j] v := ⟨_, WittVector.eq_iterate_verschiebung hy⟩
  rw [← iterate_map_add]
  refine ⟨fun l hl => WittVector.iterate_verschiebung_coeff_eq_zero _ hl, ?_⟩
  have h1 := WittVector.iterate_verschiebung_coeff (u + v) j 0
  have h2 := WittVector.iterate_verschiebung_coeff u j 0
  have h3 := WittVector.iterate_verschiebung_coeff v j 0
  simp only [zero_add] at h1 h2 h3
  rw [h1, h2, h3, WittVector.add_coeff_zero]
end Eq2

theorem add_coeff_sub_coeff (A : Subring S) (j : ℕ) (ha : ∀ l < j, a.coeff l ∈ A) (hb : ∀ l < j, b.coeff l ∈ A) :
    (a + b).coeff j - a.coeff j - b.coeff j ∈ A := by
  classical
  let P : ℕ → Prop := fun l => l < j
  have selMat : ∀ (Q : ℕ → Prop) [DecidablePred Q] (x : WittVector p S) (l : ℕ),
      (WittVector.select Q x).coeff l = if Q l then x.coeff l else 0 := by
    intro Q _ x l; simp [WittVector.select]
  set c := WittVector.select P a + WittVector.select P b with hc
  have h6 : ∀ l, c.coeff l ∈ A := by
    have : c ∈ mapSubtypeRange A := by
      refine add_mem (mem_mapSubtype_iff_coeff.2 fun l => ?_) (mem_mapSubtype_iff_coeff.2 fun l => ?_) <;>
      · rw [selMat]; split_ifs with h
        · first | exact ha l h | exact hb l h
        · exact zero_mem _
    exact mem_mapSubtype_iff_coeff.1 this
  set a2 := WittVector.select (fun i => ¬P i) a
  set mulPow2 := WittVector.select (fun i => ¬P i) b
  set c2 := WittVector.select (fun i => ¬P i) c
  have hi : ∀ (x : WittVector p S), ∀ l < j, (WittVector.select (fun i => ¬P i) x).coeff l = 0 := by
    intro x l hl; rw [selMat]; simp [P, hl]
  have e : a + b = WittVector.select P c + (c2 + (a2 + mulPow2)) := by
    have fieldMulEqProdFinPow : WittVector.select P a + a2 = a := WittVector.select_add_select_not P a
    have mulSubEq : WittVector.select P b + mulPow2 = b := WittVector.select_add_select_not P b
    rw [← add_assoc, WittVector.select_add_select_not, hc]
    linear_combination -fieldMulEqProdFinPow - mulSubEq
  have hab := Eq2.lt_add_coeff_eq (hi a) (hi b)
  have hcab := Eq2.lt_add_coeff_eq (x := c2) (hi c) hab.1
  rw [e, WittVector.coeff_add_of_disjoint j, hcab.2, hab.2]
  · rw [selMat, if_neg (lt_irrefl j)]
    have h1 : c2.coeff j = c.coeff j := by rw [selMat]; simp [P]
    have h2 : a2.coeff j = a.coeff j := by rw [selMat]; simp [P]
    have h3 : mulPow2.coeff j = b.coeff j := by rw [selMat]; simp [P]
    rw [h1, h2, h3]
    convert h6 j using 1; ring
  · intro l
    by_cases hl : l < j
    · exact Or.inr (hcab.1 l hl)
    · left; rw [selMat, if_neg hl]

end NSAux32
