module
public import Support.NSAux.MapRingHomActOnEq
public import Support.NSAux.NSCoeffMemVariable.EqZeroAndPderivEq
public import Support.NSAux.NSCoeffOneEq.SumMemRangeAddOneCoeffPow

@[expose] public section

noncomputable section
namespace NSAux32
open MvPolynomial
open scoped Polynomial ENNReal

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

namespace NSEqCarrierEq

theorem map_eq_map_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] (f : B →+* C) (g : A →+* B)
    (x : WittVector p A) : WittVector.map f (WittVector.map g x) = WittVector.map (f.comp g) x := by
  ext j; simp

theorem map_eq4 {A : Type*} [CommRing A] (f : A →+* A) (hf : ∀ x, f x = x) (x : WittVector p A) :
    WittVector.map f x = x := by
  ext j; simp [hf]

theorem shift_coeff_zero_eq (i : Fin n) (P : MvPolynomial (V n) k) : (shift p k i P).coeff 0 = P := by
  let φ : (MvPolynomial (V n) k)[X] →ₐ[k] MvPolynomial (V n) k :=
    (Polynomial.aeval (0 : MvPolynomial (V n) k)).restrictScalars k
  have h := eq_map_ringHom φ (fun i' => WittVector.map Polynomial.C (genPt p k i') +
    if i' = i then WittVector.teichmuller p Polynomial.X else 0) P
  have e : (fun i' => WittVector.map (φ : _ →+* _) (WittVector.map Polynomial.C (genPt p k i') +
      if i' = i then WittVector.teichmuller p Polynomial.X else 0)) = genPt p k := by
    funext i'
    rw [map_add, map_eq_map_comp, map_eq4]
    · split_ifs <;> simp [φ, WittVector.map_teichmuller]
    · intro x; simp [φ]
  rw [e, genPt_eq] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  refine Eq.trans ?_ h
  simp only [φ, AlgHom.restrictScalars_apply, Polynomial.coe_aeval_eq_eval]; rfl

end NSEqCarrierEq

theorem constantCoeff_trans_eq (z : Fin n → WittVector p k) (P : MvPolynomial (V n) k) :
    constantCoeff (trans z P) = ev k z P := by
  let ψ : MvPolynomial (V n) k →ₐ[k] k := MvPolynomial.aeval (R := k) (fun _ : V n => (0 : k))
  have h := eq_map_ringHom ψ (fun i => fn274 p k _ (z i) + genPt p k i) P
  have e : (fun i => WittVector.map (ψ : MvPolynomial (V n) k →+* k)
      (fn274 p k _ (z i) + genPt p k i)) = z := by
    funext i
    rw [map_add, map_ringHom_eq2]
    have : WittVector.map (ψ : MvPolynomial (V n) k →+* k) (genPt p k i) = 0 := by
      ext j; simp [genPt, ψ]
    rw [this, add_zero]
    exact NSEqCarrierEq.map_eq4 _ (fun x => rfl) _
  rw [e] at h
  rw [← h, trans]
  simp [ψ]

theorem struct_eq_gt_shift (z : Fin n → WittVector p k) : Struct48 (fun i => shift p k i) (trans z) := by
  intro i P a
  have key : Polynomial.mapAlgHom (trans z) (shift p k i P) = shift p k i (trans z P) := by
    conv_lhs => rw [shift, eq_map_ringHom]
    conv_rhs => rw [trans, eq_map_ringHom]
    refine congrArg (fun z => ev k z P) ?_
    funext i'
    have h1 : WittVector.map ((Polynomial.mapAlgHom (trans z) : _ →ₐ[k] _) : _ →+* _)
        (WittVector.map Polynomial.C (genPt p k i')) =
        WittVector.map Polynomial.C (fn274 p k _ (z i') + genPt p k i') := by
      rw [NSEqCarrierEq.map_eq_map_comp, ← map_genPt_eq (k := k) (fun i => fn274 p k _ (z i) + genPt p k i) i',
        NSEqCarrierEq.map_eq_map_comp]
      exact congrArg (fun f => WittVector.map f _) (RingHom.ext fun x => by simp; rfl)
    have h2 : WittVector.map ((shift p k i : _ →ₐ[k] _) : _ →+* _) (genPt p k i') =
        WittVector.map Polynomial.C (genPt p k i') +
          if i' = i then WittVector.teichmuller p Polynomial.X else 0 := by
      rw [shift, map_genPt_eq]
    have h3 : WittVector.map Polynomial.C (fn274 p k (MvPolynomial (V n) k) (z i')) =
        fn274 p k (MvPolynomial (V n) k)[X] (z i') := by
      rw [fn274, fn274, NSEqCarrierEq.map_eq_map_comp]; congr 1
    rw [map_add, map_add, h1, map_ringHom_eq2, h2, map_add, h3]
    split_ifs
    · rw [WittVector.map_teichmuller]; simp; ring
    · simp
  have := congrArg (fun G => G.coeff a) key
  simpa [Polynomial.coeff_map] using this

theorem struct_mulAdd_trans (z : Fin n → WittVector p k) : Struct6 mulAddOneSectionWitt (trans z) := by
  rintro ⟨i, j⟩
  let A := (supported k {u : V n | mulAddOneSectionWitt u < mulAddOneSectionWitt ((i, j) : V n)}).toSubring
  have hlt : ∀ l < j, mulAddOneSectionWitt ((i, l) : V n) < mulAddOneSectionWitt ((i, j) : V n) := by
    intro l hl; have := i.isLt; simp only [mulAddOneSectionWitt]; nlinarith
  have hc : ∀ l, (fn274 p k (MvPolynomial (V n) k) (z i)).coeff l ∈ A := fun l => by
    simp only [fn274, WittVector.map_coeff]; exact Subalgebra.algebraMap_mem _ _
  have hu : ∀ l < j, (genPt p k i).coeff l ∈ A := fun l hl => by
    simp only [genPt, WittVector.coeff_mk]; exact (X_mem_supported).2 (hlt l hl)
  have h6 := add_coeff_sub_coeff A j (fun l _ => hc l) hu
  have e : trans z (X ((i, j) : V n)) = (fn274 p k _ (z i) + genPt p k i).coeff j := by
    simp [trans, eq_one_coeff_one]
  rw [e]
  have hX : (genPt p k i).coeff j = X (i, j) := by simp [genPt]
  have e2 : (fn274 p k _ (z i) + genPt p k i).coeff j - X (i, j) =
      ((fn274 p k _ (z i) + genPt p k i).coeff j - (fn274 p k _ (z i)).coeff j - (genPt p k i).coeff j) +
        (fn274 p k _ (z i)).coeff j := by rw [hX]; ring
  rw [e2]; exact A.add_mem h6 (hc j)

namespace NSEqCarrierEq

theorem shift_eq_map_genPt (i : Fin n) (v : V n) : shift p k i (X v) =
    (WittVector.map Polynomial.C (genPt p k v.1) +
      if v.1 = i then WittVector.teichmuller p Polynomial.X else 0).coeff v.2 := by
  simp [shift, eq_one_coeff_one]

theorem map_genPt_coeff_eq (i : Fin n) (j : ℕ) :
    (WittVector.map Polynomial.C (genPt p k i)).coeff j = Polynomial.C (X (i, j)) := by
  simp [genPt]

theorem teichmuller_mvPolynomial_coeff_mem (s : Set (V n)) (l a : ℕ) :
    ((WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l).coeff a ∈
      supported k s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [WittVector.teichmuller_coeff_zero, Polynomial.coeff_X]
    split_ifs
    exacts [Subalgebra.one_mem _, Subalgebra.zero_mem _]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hl]; simp

theorem fn191 (i : Fin n) (v : V n) (a : ℕ) :
    (shift p k i (X v)).coeff a ∈ supported k {u | mulAddOneSectionWitt u ≤ mulAddOneSectionWitt v} := by
  obtain ⟨i', j⟩ := v
  rw [shift_eq_map_genPt]
  by_cases h : i' = i
  · subst h
    simp only [if_true]
    let s : Set (V n) := {u | mulAddOneSectionWitt u < mulAddOneSectionWitt ((i', j) : V n)}
    let B := Polynomial.liftsRing ((supported k s).toSubring.subtype)
    have h8 : ∀ G : (MvPolynomial (V n) k)[X], (∀ a, G.coeff a ∈ supported k s) → G ∈ B := by
      intro G hG
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts]
      intro a; exact ⟨⟨_, hG a⟩, rfl⟩
    have h9 : ∀ G ∈ B, ∀ a, G.coeff a ∈ supported k s := by
      intro G hG a
      rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts] at hG
      obtain ⟨⟨x, hx⟩, e⟩ := hG a
      rw [← e]; exact hx
    have hlt : ∀ l < j, mulAddOneSectionWitt ((i', l) : V n) < mulAddOneSectionWitt ((i', j) : V n) := by
      intro l hl; have := i'.isLt; simp only [mulAddOneSectionWitt]; nlinarith
    have ha : ∀ l < j, (WittVector.map Polynomial.C (genPt p k i')).coeff l ∈ B := by
      intro l hl; apply h8; intro a
      rw [map_genPt_coeff_eq, Polynomial.coeff_C]
      split_ifs
      exacts [(X_mem_supported).2 (hlt l hl), Subalgebra.zero_mem _]
    have hb : ∀ l < j, (WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])).coeff l ∈ B :=
      fun l _ => h8 _ fun a => teichmuller_mvPolynomial_coeff_mem s l a
    have h6 := h9 _ (add_coeff_sub_coeff B j ha hb) a
    have hmono : supported k s ≤ supported k {u | mulAddOneSectionWitt u ≤ mulAddOneSectionWitt ((i', j) : V n)} :=
      supported_mono fun u (hu : mulAddOneSectionWitt u < _) => show mulAddOneSectionWitt u ≤ _ from le_of_lt hu
    set x := WittVector.map Polynomial.C (genPt p k i')
    set y := WittVector.teichmuller p (Polynomial.X : (MvPolynomial (V n) k)[X])
    have e : (x + y).coeff j = ((x + y).coeff j - x.coeff j - y.coeff j) + x.coeff j + y.coeff j := by
      ring
    rw [e, Polynomial.coeff_add, Polynomial.coeff_add]
    refine Subalgebra.add_mem _ (Subalgebra.add_mem _ (hmono (by simpa using h6)) ?_)
      (teichmuller_mvPolynomial_coeff_mem _ j a)
    rw [map_genPt_coeff_eq, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show mulAddOneSectionWitt _ ≤ mulAddOneSectionWitt _ from le_rfl), Subalgebra.zero_mem _]
  · simp only [h, if_false, add_zero, map_genPt_coeff_eq, Polynomial.coeff_C]
    split_ifs
    exacts [(X_mem_supported).2 (show mulAddOneSectionWitt _ ≤ mulAddOneSectionWitt _ from le_rfl), Subalgebra.zero_mem _]

end NSEqCarrierEq

namespace NSEqCarrierEq

def eqCarrierEq (σ : Type*) (w : σ → ℕ) : RFiltration (MvPolynomial σ k)[X] where
  F x := { carrier := {G | ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x}
           zero_mem' := fun a c hc => by simp at hc
           add_mem' := fun {G H} hG hH a c hc => by
             classical
             rw [Polynomial.coeff_add] at hc
             rcases Finset.mem_union.mp (support_add hc) with h | h
             exacts [hG a c h, hH a c h]
           neg_mem' := fun {G} hG a c hc => hG a c (by simpa using hc) }
  one := by
    intro a c hc
    rw [Polynomial.coeff_one] at hc
    split_ifs at hc with h
    · subst h; rw [← C_1] at hc; rw [NSAevalEqGt3.eq_zero20 hc]; simp
    · simp at hc
  mul := by
    intro x y G H hG hH a c hc
    classical
    rw [Polynomial.coeff_mul] at hc
    obtain ⟨⟨b, d⟩, x2, hc'⟩ := Finset.mem_biUnion.mp (support_sum hc)
    obtain ⟨c1, h1, c2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hc')
    have hbd' : b + d = a := by simpa using x2
    have e1 := hG b c1 h1
    have e2 := hH d c2 h2
    rw [← e1, ← e2, map_add, ← hbd']; push_cast; ring

theorem mem_eqCarrier_iff_mem {σ : Type*} {w : σ → ℕ} {x : ℤ} {G : (MvPolynomial σ k)[X]} :
    G ∈ (eqCarrierEq σ w).F x ↔ ∀ a, ∀ c ∈ (G.coeff a).support, ((Finsupp.weight w c + a : ℕ) : ℤ) = x :=
  Iff.rfl

theorem hom (i : Fin n) (v : V n) (a : ℕ) :
    ∀ c ∈ ((shift p k i (X v)).coeff a).support, Finsupp.weight (pow5 p) c + a = pow5 p v := by
  let Φ := eqCarrierEq (k := k) (V n) (pow5 p)
  have hx : LeCoeffMemMulPow Φ 1 v.2 (WittVector.map Polynomial.C (genPt p k v.1)) := by
    intro j _
    rw [map_genPt_coeff_eq, mem_eqCarrier_iff_mem]
    intro a c hc
    rw [Polynomial.coeff_C] at hc
    split_ifs at hc with h
    · subst h; rw [NSAevalEqGt3.eq_single_one2 hc, NSAevalEqGt3.weight_single_one_eq2]; simp [pow5]
    · simp at hc
  have hy : LeCoeffMemMulPow Φ 1 v.2 (if v.1 = i then WittVector.teichmuller p
      (Polynomial.X : (MvPolynomial (V n) k)[X]) else 0) := by
    split_ifs
    · apply LeCoeffMemMulPow.leCoeff_teichmuller
      rw [mem_eqCarrier_iff_mem]
      intro a c hc
      rw [Polynomial.coeff_X] at hc
      split_ifs at hc with h
      · subst h; rw [← C_1] at hc; rw [NSAevalEqGt3.eq_zero20 hc]; simp
      · simp at hc
    · exact LeCoeffMemMulPow.trivObj
  have := (hx.add hy) v.2 le_rfl
  rw [← shift_eq_map_genPt, mem_eqCarrier_iff_mem] at this
  intro c hc
  have h := this a c hc
  simp only [one_mul] at h
  exact_mod_cast h

def field2 (i : Fin n) : Derivation k (MvPolynomial (V n) k) (MvPolynomial (V n) k) where
  toFun P := (shift p k i P).coeff 1
  map_add' P Q := by simp
  map_smul' c P := by simp
  map_one_eq_zero' := by simp [Polynomial.coeff_one]
  leibniz' P Q := by
    show (shift p k i (P * Q)).coeff 1 = P • (shift p k i Q).coeff 1 + Q • (shift p k i P).coeff 1
    rw [map_mul, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [shift_coeff_zero_eq, smul_eq_mul]
    ring

theorem field_eq_shift_coeff (i : Fin n) (P : MvPolynomial (V n) k) :
    field2 (p := p) i P = (shift p k i P).coeff 1 := rfl

end NSEqCarrierEq

theorem struct_pow_mulAdd_eq [CharP k p] [PerfectRing k p] :
    Struct55 (pow5 p) (mulAddOneSectionWitt (n := n)) (fun i => shift p k i) where
  zeroLt v := pow_pos (Fact.out : p.Prime).pos _
  aux54 := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change a * n + i = b * n + j at h
    have hi := i.isLt; have hj := j.isLt
    have h1 : a = b := by
      have : (a * n + i) / n = (b * n + j) / n := congrArg (· / n) h
      rwa [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, zero_add,
        Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add] at this
    subst h1
    have : (i : ℕ) = j := by omega
    exact Prod.ext (Fin.ext this) rfl
  zero i P := NSEqCarrierEq.shift_coeff_zero_eq i P
  hom i v a := NSEqCarrierEq.hom i v a
  supp i v a := NSEqCarrierEq.fn191 i v a
  ker F hF := by
    by_contra h8
    push Not at h8
    apply not_irreducible (p := p) _ hF
    rintro ⟨i, j⟩
    refine pderiv_eq_zero3 i (NSEqCarrierEq.field2 (p := p) i) ?_ ?_ ?_ (h8 i) j
    · intro v fn94
      rw [NSEqCarrierEq.field_eq_shift_coeff, NSEqCarrierEq.shift_eq_map_genPt]
      simp [fn94]
    · rw [NSEqCarrierEq.field_eq_shift_coeff, NSEqCarrierEq.shift_eq_map_genPt]
      simp [WittVector.add_coeff_zero]
    · intro j hj
      have h := sum_mem_range_add_one_coeff_pow (genPt p k i) j hj
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [NSEqCarrierEq.field_eq_shift_coeff, NSEqCarrierEq.shift_eq_map_genPt]
      simp [genPt]

end NSAux32
