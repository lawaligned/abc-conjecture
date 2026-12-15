module
public import Arithmetic.V.VarWtEq

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace NS287.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Struct69 k F]

theorem degree_sub_finrankVariable_le {D E : impVariableDef k F} (hD : D ≤ E) : D.degree - finrankVariableDef D ≤ E.degree - finrankVariableDef E := by
  have := finrankVariable_le_finrankVariable_sub_add E (sub_nonneg.2 hD)
  rw [sub_sub_cancel, map_sub] at this
  omega

omit [IsAlgClosed k] [Struct69 k F] in
theorem varWt_mem_spanRange (f : F) : varWt k f ∈ spanRangeVarWt k F := Submodule.subset_span ⟨f, rfl⟩

omit [IsAlgClosed k] [Struct69 k F] in
theorem ne_zero37 {D : impVariableDef k F} (hD : 0 < finrankVariableDef D) : ∃ f ∈ eqGtEq4 D, f ≠ 0 :=
  (eqGtEq4 D).exists_mem_ne_zero_of_ne_bot fun e => by
    rw [finrankVariableDef, e, finrank_bot] at hD
    exact hD.false

theorem degree_eq_zero_and {D : impVariableDef k F} (hD : 0 < finrankVariableDef D) :
    ∃ A : impVariableDef k F, A.degree = 0 ∧ 0 ≤ D + A ∧ ∀ E, finrankVariableDef (E + A) = finrankVariableDef E := by
  obtain ⟨f, f1, x2⟩ := ne_zero37 hD
  exact ⟨varWt k f, varWt_degree_eq_zero f, add_comm D _ ▸ (mem_eqGt_iff_zero x2).1 f1, finrankVariable_add_eq_finrankVariable (varWt_mem_spanRange f)⟩

theorem zero_le_and_mem (f : F) : ∃ E : impVariableDef k F, 0 ≤ E ∧ f ∈ eqGtEq4 E := by
  rcases eq_or_ne f 0 with rfl | x2
  · exact ⟨0, le_rfl, zero_mem _⟩
  exact ⟨-varWt k f ⊔ 0, le_sup_right, eqGt_le_eqGt3 le_sup_left ((mem_eqGt_iff_zero x2).2 (by simp))⟩

omit [IsAlgClosed k] [Struct69 k F] in
theorem pow_mem_eqGt_smul {H : impVariableDef k F} {t : F} (hH : t ∈ eqGtEq4 H) (i : ℕ) : t ^ i ∈ eqGtEq4 (i • H) := by
  induction i with
  | zero => exact mem_eqGt_iff_one.2 fun v => by simp
  | succ i ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_eqGt_add ih hH

omit [IsAlgClosed k] [Struct69 k F] in
theorem linearIndependent_eq_gt_pow {t : F} (h : Transcendental k t) : LinearIndependent k fun i : ℕ => t ^ i := by
  have := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval t).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 h))
  simpa [Function.comp_def, Polynomial.aeval_monomial] using this

theorem smul_varWt_degree_sub {t : F} (h : Transcendental k t) :
    ∃ M : ℤ, ∀ n : ℕ, (n • (varWt k t)⁻).degree - finrankVariableDef (n • (varWt k t)⁻) ≤ M := by
  have := finiteDimensional4 h
  have t0 : t ≠ 0 := fun c => h (c ▸ isAlgebraic_zero)
  have hH : t ∈ eqGtEq4 (varWt k t)⁻ := (mem_eqGt_iff_zero t0).2 (by
    rw [← eq_add_of_sub_eq (posPart_sub_negPart (varWt k t))]
    exact posPart_nonneg _)
  have hd := degree_eq_finrank h
  have H0 := negPart_nonneg (varWt k t)
  generalize (varWt k t)⁻ = H at hH hd H0
  let e := finBasis k⟮t⟯ F
  choose E x3 x4 using fun j => zero_le_and_mem (k := k) (e j)
  have s0 : 0 ≤ ∑ j, E j := Finset.sum_nonneg fun j _ => x3 j
  refine ⟨(∑ j, E j).degree, fun n => (degree_sub_finrankVariable_le (le_add_of_nonneg_right s0)).trans ?_⟩
  have field51 : LinearIndependent k fun i : Fin n => AdjoinSimple.gen k t ^ i.val :=
    .of_comp k⟮t⟯.val.toLinearMap ((linearIndependent_eq_gt_pow h).comp _ Fin.val_injective)
  have addOneMulAddField := linearIndependent_smul field51 e.linearIndependent
  have m : ∀ q : Fin n × Fin (finrank k⟮t⟯ F),
      AdjoinSimple.gen k t ^ q.1.val • e q.2 ∈ eqGtEq4 (n • H + ∑ j, E j) := fun q =>
    mul_mem_eqGt_add (eqGt_le_eqGt3 (nsmul_le_nsmul_left H0 q.1.2.le) (pow_mem_eqGt_smul hH _))
      (eqGt_le_eqGt3 (Finset.single_le_sum (fun j _ => x3 j) (Finset.mem_univ _)) (x4 q.2))
  have mulLogAddOneMul := (LinearIndependent.of_comp (v := fun q => (⟨_, m q⟩ : eqGtEq4 _)) (eqGtEq4 _).subtype
    addOneMulAddField).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at mulLogAddOneMul
  rw [map_add, map_nsmul, hd, nsmul_eq_mul, finrankVariableDef]
  have : (n : ℤ) * finrank k⟮t⟯ F ≤ finrank k (eqGtEq4 (n • H + ∑ j, E j)) := by exact_mod_cast mulLogAddOneMul
  omega

theorem degree_sub_finrankVariable_le2 : ∃ M : ℤ, ∀ D : impVariableDef k F, D.degree - finrankVariableDef D ≤ M := by
  obtain ⟨t, h, _⟩ := Struct69.ex (k := k) (F := F)
  obtain ⟨M, hM⟩ := smul_varWt_degree_sub h
  have hd := degree_eq_finrank h
  generalize (varWt k t)⁻ = H at hM hd
  refine ⟨M, fun D => (degree_sub_finrankVariable_le (le_sup_left (b := 0))).trans ?_⟩
  let n := (M + (D ⊔ 0).degree + 1).toNat
  have h1 := hM n
  have h2 := finrankVariable_le_finrankVariable_sub_add (n • H) (le_sup_right : 0 ≤ D ⊔ 0)
  have h3 : (n : ℤ) ≤ (n • H).degree := by
    rw [map_nsmul, hd, nsmul_eq_mul]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast finrank_pos)
  obtain ⟨A, a1, a2, a3⟩ := degree_eq_zero_and (D := n • H - D ⊔ 0) (by omega)
  have h4 := degree_sub_finrankVariable_le (D := D ⊔ 0 - A) (E := n • H) (by
    rw [← sub_nonneg]; convert a2 using 1; abel)
  rw [← a3, sub_add_cancel, map_sub, a1] at h4
  omega

theorem genus2 : ∃ g, Genus2 k F g := by
  obtain ⟨M, hM⟩ := degree_sub_finrankVariable_le2 (k := k) (F := F)
  obtain ⟨_, ⟨D₀, rfl⟩, h⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ D : impVariableDef k F, D.degree - finrankVariableDef D = z) ⟨M, by rintro _ ⟨D, rfl⟩; exact hM D⟩
    ⟨_, 0, rfl⟩
  replace h := fun D : impVariableDef k F => h _ ⟨D, rfl⟩
  have h6 := h 0
  have h8 := finrankVariable_le_degree_add_one (k := k) (F := F) (D := 0) (by simp)
  rw [map_zero] at h6 h8
  refine ⟨(D₀.degree - finrankVariableDef D₀ + 1).toNat, D₀.degree + (D₀.degree - finrankVariableDef D₀ + 1), fun D hD => ?_⟩
  have h9 := h (D - D₀)
  rw [map_sub] at h9
  obtain ⟨A, a1, a2, a3⟩ := degree_eq_zero_and (D := D - D₀) (by omega)
  have h10 := degree_sub_finrankVariable_le (D := D₀) (E := D + A) (by rw [← sub_nonneg]; convert a2 using 1; abel)
  have field103 := h D
  rw [a3, map_add, a1] at h10
  omega

omit [IsAlgClosed k] [Struct69 k F] in
theorem one_le_exp_sub {P : fn3 k F} {f : F} {n : ℤ} (h : P.1 f < WithZero.exp n) :
    P.1 f ≤ WithZero.exp (n - 1) := by
  rcases eq_or_ne (P.1 f) 0 with z | z
  · rw [z]; exact zero_le
  rw [← WithZero.exp_log z, WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_log z, WithZero.exp_le_exp]
  omega

omit [IsAlgClosed k] [Struct69 k F] in
theorem one_eq_exp2 {D : impVariableDef k F} {P : fn3 k F} {f : F} (h : f ∈ eqGtEq4 D) (h' : f ∉ eqGtEq4 (D - pointOf P)) :
    P.1 f = WithZero.exp (D P) := by
  by_contra c
  refine h' (mem_eqGt_iff_one.2 fun v => ?_)
  rcases eq_or_ne v P with rfl | e
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same]
    exact one_le_exp_sub (lt_of_le_of_ne (mem_eqGt_iff_one.1 h v) c)
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne e, sub_zero]
    exact mem_eqGt_iff_one.1 h v

omit [IsAlgClosed k] [Struct69 k F] in
theorem not_mem_eqGt_sub_pointOf {D : impVariableDef k F} {P : fn3 k F} {f : F} (h : P.1 f = WithZero.exp (D P)) :
    f ∉ eqGtEq4 (D - pointOf P) := fun c => by
  have := mem_eqGt_iff_one.1 c P
  rw [h, WithZero.exp_le_exp, Finsupp.sub_apply, Finsupp.single_eq_same] at this
  omega

omit [Struct69 k F] in
theorem one_eq_exp {A : impVariableDef k F} {W : Submodule k F} (hW : W ≤ eqGtEq4 A) (S : Finset (fn3 k F))
    (h : ∀ P ∈ S, ¬ W ≤ eqGtEq4 (A - pointOf P)) : ∃ f ∈ W, ∀ P ∈ S, P.1 f = WithZero.exp (A P) := by
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun P : S => (eqGtEq4 (A - pointOf P.1)).comap W.subtype) fun P e => h P P.2 fun x hx =>
      e.ge (Submodule.mem_top (x := (⟨x, hx⟩ : W)))
  exact ⟨x, x.2, fun P hP => one_eq_exp2 (hW x.2) (hx ⟨P, hP⟩)⟩

omit [IsAlgClosed k] [Struct69 k F] in
theorem eq_sub3 {P : fn3 k F} {f : F} {n : ℤ} (h : P.1 f = WithZero.exp n) : P.fn66 f = -n := by
  rw [fn3.fn66, h, WithZero.log_exp]

theorem genus2_existsGenus : Genus2 k F (existsGenus2Zero k F) := by
  rw [existsGenus2Zero, dif_pos genus2]
  exact genus2.choose_spec

theorem Genus2.eq {g : ℕ} (h : Genus2 k F g) : g = existsGenus2Zero k F := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := genus2_existsGenus (k := k) (F := F)
  obtain ⟨P⟩ := (infiniteInst (k := k) (F := F)).nonempty
  have a := hN (Finsupp.single P (max N N')) (by simp)
  have b := hN' (Finsupp.single P (max N N')) (by simp)
  omega

theorem degree_add_one_le (D : impVariableDef k F) : D.degree + 1 ≤ (finrankVariableDef D : ℤ) + existsGenus2Zero k F := by
  obtain ⟨N, hN⟩ := genus2_existsGenus (k := k) (F := F)
  obtain ⟨P⟩ := (infiniteInst (k := k) (F := F)).nonempty
  have a := hN (D + Finsupp.single P ((N - D.degree).toNat : ℤ)) (by
    rw [map_add, Finsupp.degree_single]; omega)
  have b := degree_sub_finrankVariable_le (D := D) (E := D + Finsupp.single P ((N - D.degree).toNat : ℤ))
    (le_add_of_nonneg_right (Finsupp.single_nonneg.2 (by omega)))
  omega

theorem finrankVariable_add_existsGenus_eq {D E : impVariableDef k F} (h : D ≤ E) (hD : (finrankVariableDef D : ℤ) + existsGenus2Zero k F = D.degree + 1) :
    (finrankVariableDef E : ℤ) + existsGenus2Zero k F = E.degree + 1 := by
  have := degree_sub_finrankVariable_le h
  have := degree_add_one_le E
  omega

theorem one_one2 {A : impVariableDef k F} (L : Submodule k F) (hL : L ≤ eqGtEq4 A)
    (hb : ∀ P : fn3 k F, ∃ s ∈ L, P.1 s = WithZero.exp (A P)) :
    ∃ a ∈ L, ∃ b ∈ L, ∀ P : fn3 k F, P.1 a = WithZero.exp (A P) ∨ P.1 b = WithZero.exp (A P) := by
  obtain ⟨P₀⟩ := (infiniteInst (k := k) (F := F)).nonempty
  obtain ⟨s, hs, hi⟩ := hb P₀
  have s0 : s ≠ 0 := fun c => by simpa [c] using hi.symm
  obtain ⟨b, b₁, b₂⟩ := one_eq_exp hL (A + varWt k s).support fun P _ c =>
    (hb P).elim fun j hj => not_mem_eqGt_sub_pointOf hj.2 (c hj.1)
  refine ⟨s, hs, b, b₁, fun P => ?_⟩
  by_cases c : P ∈ (A + varWt k s).support
  · exact .inr (b₂ P c)
  · rw [Finsupp.notMem_support_iff, Finsupp.add_apply, varWt_eq] at c
    exact .inl (by rw [P.one_eq10 s0, show -P.fn66 s = A P by omega])

theorem one_eq_exp_of_exists_impVariable : ∃ N : ℕ, (∀ D : impVariableDef k F, (N : ℤ) ≤ D.degree →
    (finrankVariableDef D : ℤ) + existsGenus2Zero k F = D.degree + 1) ∧ ∀ A : impVariableDef k F, (N : ℤ) ≤ A.degree →
      ∀ P : fn3 k F, ∃ s ∈ eqGtEq4 A, P.1 s = WithZero.exp (A P) := by
  obtain ⟨N, hN⟩ := genus2_existsGenus (k := k) (F := F)
  refine ⟨(N + 1).toNat, fun D h => hN D (by omega), fun A h P => ?_⟩
  have b := hN A (by omega)
  have b' := hN (A - pointOf P) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at b'
  obtain ⟨s, s1, s2⟩ := SetLike.not_le_iff_exists.1 fun c : eqGtEq4 A ≤ eqGtEq4 (A - pointOf P) => by
    have a : finrankVariableDef _ ≤ finrankVariableDef _ := Submodule.finrank_mono c
    omega
  exact ⟨s, s1, one_eq_exp2 s1 s2⟩

theorem aux420 (o : fn3 k F) (f : F) : ∃ (n : ℕ) (a b : F), a ∈ eqGtEq4 (n • pointOf o) ∧
    b ∈ eqGtEq4 (n • pointOf o) ∧ b ≠ 0 ∧ f = a / b := by
  obtain ⟨E, x3, hE⟩ := zero_le_and_mem (k := k) f
  let n := (E.degree + existsGenus2Zero k F).toNat
  have r := degree_add_one_le (n • pointOf o - E)
  rw [map_sub, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one] at r
  obtain ⟨b, hb, inlAbbrevFinPow⟩ := ne_zero37 (D := n • pointOf o - E) (by omega)
  refine ⟨n, f * b, b, ?_, eqGt_le_eqGt3 (sub_le_self _ x3) hb, inlAbbrevFinPow, (mul_div_cancel_right₀ f inlAbbrevFinPow).symm⟩
  simpa using mul_mem_eqGt_add hE hb

theorem existsGenus_eq_zero {t : F} (ht : k⟮t⟯ = ⊤) : existsGenus2Zero k F = 0 := by
  obtain ⟨e, e1, e2⟩ := none_eq_sub_one ht
  obtain ⟨N, hN⟩ := genus2_existsGenus (k := k) (F := F)
  have tr : Transcendental k t := transcendental_iff_not_mem_range.2 (by
    rintro ⟨a, rfl⟩
    rw [fn3.algebraMap_eq_zero] at e1
    omega)
  have t0 : t ≠ 0 := fun c => tr (c ▸ isAlgebraic_zero)
  have hH : t ∈ eqGtEq4 (pointOf (e none)) := (mem_eqGt_iff_zero t0).2 (by
    have := e2 0
    rw [map_zero, sub_zero] at this
    rw [this, sub_add_cancel]
    exact Finsupp.single_nonneg.2 zero_le_one)
  have m : ∀ i : Fin (N.toNat + 1), t ^ i.1 ∈ eqGtEq4 (N.toNat • pointOf (e none)) := fun i =>
    eqGt_le_eqGt3 (nsmul_le_nsmul_left (Finsupp.single_nonneg.2 zero_le_one) (Nat.le_of_lt_succ i.2))
      (pow_mem_eqGt_smul hH _)
  have l := (LinearIndependent.of_comp (v := fun i => (⟨_, m i⟩ : eqGtEq4 _)) (eqGtEq4 _).subtype
    ((linearIndependent_eq_gt_pow tr).comp _ Fin.val_injective)).fintype_card_le_finrank
  have d : (N.toNat • pointOf (e none)).degree = N.toNat := by simp
  have := hN (N.toNat • pointOf (e none)) (by omega)
  rw [Fintype.card_fin] at l
  rw [finrankVariableDef] at this
  omega

end NS287.V

end
