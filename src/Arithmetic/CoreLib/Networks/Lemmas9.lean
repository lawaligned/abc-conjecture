module

public import Arithmetic.CoreLib.Networks.AbsProdImpPowerOfAbs
public import Arithmetic.CoreLib.Networks.ExistsAtDefSumBoxProdEq

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace CoreLib.Networks.NSEq26
variable {V : Type} {arg77 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (arg77 v)] [∀ v, Fintype (Wo v)]

abbrev PredFinImp (arg77 Wo : V → Type) (m ν : ℕ) : Type := (∀ s : Pred9 V m, Fin ν → arg77 s.1.2 × Wo s.1.2) → ℚ

abbrev sumOneOneDef (y : V → Plane) (m : ℕ) (s : Pred9 V m) : Plane := sumOneSmul y s.1

def ExistsEqZeroOrEq (T : (∀ v, arg77 v × Wo v) → ℚ) (m R ν : ℕ) (a : PredFinImp arg77 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((prodImpFin T m R).powerOf ν).fn39 u θ

variable {T : (∀ v, arg77 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def fn211 (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem existsEq_mul_eq_gt {a : ι → PredFinImp arg77 Wo m ν} (h : ∀ i, ExistsEqZeroOrEq T m R ν (a i)) (w : Fin n → ι) :
    ExistsEqZeroOrEq T m R (n * ν) fun x => prodEqGt a w fun s => fn211 _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', x2, h'⟩ := (prodImpFin T m R).powerOf_mul_eq_prod_of_exists_eq n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', x2, funext fun x => ?_⟩
  rw [h', prodEqGt]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem ExistsEqZeroOrEq.aux416 {a : PredFinImp arg77 Wo m ν} (h : ExistsEqZeroOrEq T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : PredFinImp arg77 Wo m (n * ν), ExistsEqZeroOrEq T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : Pred9 V m → Plane), G.val (defSumLogStruct a' p) = n * G.val (defSumLogStruct a p) := by
  have e : ExistsImpAndExistsImpTheoremImp (fun x => prodEqGt (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => fn211 _ n ν (x s))
      (powerOf n a) := ExistsImpAndExistsImpTheoremImp.existsImp12 (fun _ => fn211 _ n ν) fun _ => rfl
  exact ⟨_, existsEq_mul_eq_gt (fun _ => h) _, e.2.eq52.ne_zero14 (powerOf_ne_zero h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem aux125 [Nonempty V] (h0 : T ≠ 0) (y : V → Plane) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (h6 : ∀ G ∈ K, FintypeDecidableEqNonempty G T y c) (hs : ∀ G ∈ K, s < G.val (defSumLogStruct T y)) (m : ℕ) :
    ∃ (r n2 : ℕ), 0 < n2 ∧ ∀ ν, n2 ∣ ν → ∃ a : Fin r → PredFinImp arg77 Wo m ν, (∀ i, ExistsEqZeroOrEq T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (defSumLogStruct (a i) (sumOneOneDef y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : PredFinImp arg77 Wo m ν, ExistsEqZeroOrEq T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (defSumLogStruct a (sumOneOneDef y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, fn94⟩ := eq_zero_or_eq_one_and_prodImp G h0 y (h6 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ fn94⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a x2 ha fn94 using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (defSumLogStruct (a G) (sumOneOneDef y m))})
    (fun G => isOpen_lt continuous_const (Flat.continuous_flat_eq_gt _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, fn94 _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : PredFinImp arg77 Wo m ν', (ExistsEqZeroOrEq T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (defSumLogStruct (a G) (sumOneOneDef y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (defSumLogStruct a' (sumOneOneDef y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (x2 G).aux416 (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem aux246 {a : ι → PredFinImp arg77 Wo m ν} (ha : ∀ i, ExistsEqZeroOrEq T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : ExistsImpZero T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(prodEqGt a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := existsEq_mul_eq_gt ha w
  have := abs_prodImp_powerOf_abs (u := u) hT hR hθ fun s => (fn211 _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem exists_sumOne_prodEq_pow (F : Flat) (y : V → Plane) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, arg77 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (defSumLogStruct Y y) ≤ F.val (defSumLogStruct T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.halfPerimeter (sumOneOneDef y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → PredFinImp arg77 Wo m ν), (∀ i, ExistsEqZeroOrEq T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, Eq7 F (sumOneOneDef y m) (prodEqGt a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (defSumLogStruct T y) + Flat.halfPerimeter y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := integral_and_abs_le F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := existsEq_mul_eq_gt ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : ExistsImpEq (fun z => A fun s => (fn211 _ n ν).symm (z s)) A :=
    ExistsImpEq.sub' (fun _ => (fn211 _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (fn211 _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun x2 => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (fn211 _ n ν).symm (z s)
  · refine (F.eq52 res _).trans ((h4 (res.ne_zero14 x2)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end CoreLib.Networks.NSEq26
