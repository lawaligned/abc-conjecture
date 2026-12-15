module

public import Arithmetic.CoreLib.JetTheory.TruncateDepMapDep

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.TransferProp.NSAlong
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
  {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

abbrev eqEq9 (ξ : Jet.WittPt p ι K) (I : Jet.Mon dep) : K := Jet.ev K dep ξ (monomial I 1)

def fn255 (ξ : Jet.WittPt p ι K) : (Jet.Mon dep →₀ V) →ₗ[K] V := Finsupp.lsum K fun I => eqEq9 ξ I • LinearMap.id

omit [Fact p.Prime] in
theorem eq_sum_eq_gt_eqEq_smul (ξ : Jet.WittPt p ι K) (x : Jet.Mon dep →₀ V) : fn255 ξ x = x.sum fun I v => eqEq9 ξ I • v := rfl

omit [Fact p.Prime] in
theorem single_eq_eqEq_smul (ξ : Jet.WittPt p ι K) (I : Jet.Mon dep) (v : V) : fn255 ξ (Finsupp.single I v) = eqEq9 ξ I • v := by
  rw [eq_sum_eq_gt_eqEq_smul]
  exact Finsupp.sum_single_index (smul_zero _)

omit [Fact p.Prime] in
theorem onFinset_eq_sum_mem (ξ : Jet.WittPt p ι K) (s : Finset (Jet.Mon dep)) (f : Jet.Mon dep → V) (h : ∀ I, f I ≠ 0 → I ∈ s) :
    fn255 ξ (Finsupp.onFinset s f h) = ∑ I ∈ s, eqEq9 ξ I • f I := by
  rw [eq_sum_eq_gt_eqEq_smul, Finsupp.onFinset_sum _ fun _ => smul_zero _]

omit [Fact p.Prime] in
theorem eq_mapRange_map_zero (φ : V →ₗ[K] V') (ξ : Jet.WittPt p ι K) (x : Jet.Mon dep →₀ V) :
    φ (fn255 ξ x) = fn255 ξ (Finsupp.mapRange φ (map_zero φ) x) := by
  rw [eq_sum_eq_gt_eqEq_smul, eq_sum_eq_gt_eqEq_smul, Finsupp.sum_mapRange_index fun _ => smul_zero _, map_finsuppSum]
  simp only [map_smul]

omit [Fact p.Prime] in
theorem mem49 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : Jet.Mon dep →₀ V'} (h : ∀ I, φ (x I) ∈ N)
    (ξ : Jet.WittPt p ι K) : φ (fn255 ξ x) ∈ N := by
  rw [eq_sum_eq_gt_eqEq_smul, map_finsuppSum]
  exact N.sum_mem fun I _ => by simpa only [map_smul] using N.smul_mem _ (h I)

theorem zero_wittPt_eq_zero (x : Jet.Mon dep →₀ V) : fn255 (0 : Jet.WittPt p ι K) x = x 0 := by
  classical
  rw [eq_sum_eq_gt_eqEq_smul, Finsupp.sum_eq_single 0]
  · rw [eqEq9, Jet.zero_eq5, constantCoeff_monomial, ite_eq_left rfl, one_smul]
  · intro I _ hI
    rw [eqEq9, Jet.zero_eq5, constantCoeff_monomial, ite_eq_right hI, zero_smul]
  · intro _
    exact smul_zero _

def fn232 (Q : Jet.Alg K dep) (v : V) : Jet.Mon dep →₀ V :=
  Finsupp.onFinset Q.support (fun I => Q.coeff I • v) fun _ h => mem_support_iff.2 (left_ne_zero_of_smul h)

theorem eq_coeff_smul (Q : Jet.Alg K dep) (v : V) (I : Jet.Mon dep) : fn232 Q v I = Q.coeff I • v := rfl

omit [Fact p.Prime] in
theorem eq_dep_smul (ξ : Jet.WittPt p ι K) (Q : Jet.Alg K dep) (v : V) : fn255 ξ (fn232 Q v) = Jet.ev K dep ξ Q • v := by
  rw [fn232, onFinset_eq_sum_mem]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_smul, mul_comm, ← smul_eq_mul (Q.coeff I), ← map_smul, smul_monomial, smul_eq_mul, mul_one]

def shift (p : ℕ) [Fact p.Prime] (a : Jet.Mon dep) (Q : Jet.Alg K dep) (v : V) : Jet.Mon dep →₀ Jet.Mon dep →₀ V :=
  Finsupp.onFinset (Jet.field42 p dep K Q).support (fun J => fn232 (monomial a 1 * Jet.D p K J Q) v) fun J h =>
    mem_support_iff.2 fun h0 => h (by ext I; simp [eq_coeff_smul, Jet.eq_field_dep_coeff, h0])

theorem shift_eq_monomial_one (a J I : Jet.Mon dep) (Q : Jet.Alg K dep) (v : V) :
    shift p a Q v J I = (monomial a 1 * Jet.D p K J Q).coeff I • v := rfl

theorem shift_eq_eqEq_mul (ξ ε : Jet.WittPt p ι K) (a : Jet.Mon dep) (Q : Jet.Alg K dep) (v : V) :
    fn255 ξ (fn255 ε (shift p a Q v)) = (eqEq9 ξ a * Jet.ev K dep (ξ + ε) Q) • v := by
  rw [shift, onFinset_eq_sum_mem, map_sum, Jet.mul_mul ξ ε Q subset_rfl, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, eq_dep_smul, smul_smul, map_mul]
  congr 1
  ring

omit [Fact p.Prime] in
theorem pdeg_add_eq_pdeg_add_pdeg [DecidableEq ι] (a b : Jet.Mon dep) : Jet.pdeg p (a + b) = Jet.pdeg p a + Jet.pdeg p b :=
  funext fun _ => map_add _ _ _

theorem pdeg_add_pdeg_eq [DecidableEq ι] {a b J I : Jet.Mon dep} {v : V} (h : shift p a (monomial b (1 : K)) v J I ≠ 0) :
    Jet.pdeg p a + Jet.pdeg p b = Jet.pdeg p I + Jet.pdeg p J := by
  have h1 : I ∈ (monomial a (1 : K) * Jet.D p K J (monomial b 1)).support :=
    mem_support_iff.2 (left_ne_zero_of_smul h)
  obtain ⟨a', ha', I', hI', rfl⟩ := Finset.mem_add.1 (support_mul _ _ h1)
  obtain ⟨b', hb', e⟩ := Jet.pdeg_eq_pdeg_add2 hI'
  rw [Finset.mem_singleton.1 (support_monomial_subset ha'), pdeg_add_eq_pdeg_add_pdeg, add_assoc, ← e,
    Finset.mem_singleton.1 (support_monomial_subset hb')]

variable [Infinite K]

omit [Fact p.Prime] in
private theorem eq_zero41 {Q : Jet.Alg K dep} (h : ∀ ξ : Jet.WittPt p ι K, Jet.ev K dep ξ Q = 0) : Q = 0 := by
  refine MvPolynomial.funext fun x => ?_
  let ξ : Jet.WittPt p ι K := fun l => WittVector.mk p fun j => if h : j < dep l then x ⟨(l, j), h⟩ else 0
  have hξ : Jet.ev K dep ξ = aeval x := by
    refine algHom_ext fun v => ?_
    rw [Jet.eq_one_coeff_one, aeval_X]
    simp only [ξ, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have := h ξ
  rw [hξ] at this
  rw [map_zero]
  exact this

omit [Fact p.Prime] in
theorem eq_zero39 (φ : V →ₗ[K] V') {x : Jet.Mon dep →₀ V} (h : ∀ ξ : Jet.WittPt p ι K, φ (fn255 ξ x) = 0)
    (I : Jet.Mon dep) : φ (x I) = 0 := by
  classical
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro ℓ
  have h0 : (∑ L ∈ x.support, monomial L (ℓ (φ (x L))) : Jet.Alg K dep) = 0 := by
    refine eq_zero41 (p := p) fun ξ => ?_
    rw [← map_zero ℓ, ← h ξ, eq_sum_eq_gt_eqEq_smul, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  have h1 := congrArg (fun Q : Jet.Alg K dep => Q.coeff I) h0
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  split_ifs at h1 with hI
  · exact h1
  · rw [Finsupp.notMem_support_iff.1 hI, map_zero, map_zero]

omit [Fact p.Prime] in
theorem mem29 {N : Submodule K V} (φ : V' →ₗ[K] V) {x : Jet.Mon dep →₀ V'}
    (h : ∀ ξ : Jet.WittPt p ι K, φ (fn255 ξ x) ∈ N) (I : Jet.Mon dep) : φ (x I) ∈ N :=
  (Submodule.Quotient.mk_eq_zero N).1 <|
    eq_zero39 (N.mkQ ∘ₗ φ) (fun ξ => (Submodule.Quotient.mk_eq_zero N).2 (h ξ)) I

omit [Fact p.Prime] in
theorem eq246 {x y : Jet.Mon dep →₀ V} (h : ∀ ξ : Jet.WittPt p ι K, fn255 ξ x = fn255 ξ y) : x = y := by
  refine sub_eq_zero.1 (Finsupp.ext fun I => ?_)
  exact eq_zero39 (p := p) (LinearMap.id (R := K)) (x := x - y)
    (fun ξ => by rw [map_sub, h, sub_self, map_zero]) I

end CoreLib.JetTheory.TransferProp.NSAlong
