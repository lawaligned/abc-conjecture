module
public import Arithmetic.CoreLib.JetTheory.TheoremVarTDep

@[expose] public section

noncomputable section
namespace CoreLib.JetTheory.Jet.NSEq13
open MvPolynomial NSAux32

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem pdeg_add_eq_pdeg_add_pdeg (a b : Mon dep) : pdeg p (a + b) = pdeg p a + pdeg p b :=
  funext fun _ => map_add _ a b

theorem pdeg_zero_mon_dep_eq_zero : pdeg p (0 : Mon dep) = 0 :=
  funext fun _ => map_zero _

theorem pdeg_single_one_eq_one_eq_pow (v : VarT dep) (l : ι) :
    pdeg p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 :=
  NSAevalEqGt3.weight_single_one_eq2 _ v

variable (p dep K) in
def eqCarrierEq3 (l : ι) : RFiltration (Alg (Alg K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((pdeg p a l + pdeg p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [NSAevalEqGt3.eq_zero20 ha, pdeg_zero_mon_dep_eq_zero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', pdeg_add_eq_pdeg_add_pdeg, pdeg_add_eq_pdeg_add_pdeg]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomial_alg_dep_mem (l : ι) (I a : Mon dep) (c : K) :
    (monomial I (monomial a c) : Alg (Alg K dep) dep) ∈ (eqCarrierEq3 p dep K l).F (pdeg p a l + pdeg p I l : ℕ) := by
  intro I' a' ha
  rw [coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  · simp at ha

variable [Fact p.Prime]

theorem field_dep_mem_eqCarrier (l : ι) (v : VarT dep) :
    field42 p dep K (X v) ∈ (eqCarrierEq3 p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have h6 : ∀ t : VarT dep, ((pdeg p (Finsupp.single t 1) l : ℕ) : ℤ) =
      (if t.1.1 = l then 1 else 0) * (p : ℤ) ^ t.1.2 := by
    intro t
    rw [pdeg_single_one_eq_one_eq_pow]
    split_ifs <;> simp
  have hw : LeCoeffMemMulPow (eqCarrierEq3 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : Alg K dep →+* Alg (Alg K dep) dep) (genPt p dep K v.1.1)) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_alg_dep_mem (p := p) l 0 (Finsupp.single (theoremVarTDep _ i hi') 1) (1 : K)
    rw [pdeg_zero_mon_dep_eq_zero, Pi.zero_apply, add_zero, h6] at h
    rw [WittVector.map_coeff, genPt_dep_coeff_eq hi']
    exact h
  have he : LeCoeffMemMulPow (eqCarrierEq3 p dep K l) (if v.1.1 = l then 1 else 0) v.1.2 (genPt p dep (Alg K dep) v.1.1) := by
    intro i hi
    have hi' : i < dep v.1.1 := lt_of_le_of_lt hi v.2
    have h := monomial_alg_dep_mem (p := p) l (Finsupp.single (theoremVarTDep _ i hi') 1) 0 (1 : K)
    rw [pdeg_zero_mon_dep_eq_zero, Pi.zero_apply, zero_add, h6] at h
    rw [genPt_dep_coeff_eq hi']
    exact h
  have h := (hw.add he) v.1.2 le_rfl
  rw [field_dep_eq_map]
  convert h using 2
  split_ifs <;> simp

theorem field_dep_monomial_mem (l : ι) (b : Mon dep) (c : K) :
    field42 p dep K (monomial b c) ∈ (eqCarrierEq3 p dep K l).F (pdeg p b l) := by
  have hC : ∀ c : K, algebraMap K (Alg (Alg K dep) dep) c ∈ (eqCarrierEq3 p dep K l).F 0 := fun c => by
    have h := monomial_alg_dep_mem (p := p) l (0 : Mon dep) 0 c
    rw [pdeg_zero_mon_dep_eq_zero] at h
    exact h
  rw [aeval_unique (field42 p dep K)]
  refine RFiltration.aeval_mem4 _ hC (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => field_dep_mem_eqCarrier l v) fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact weight_eq_eq_weight b

theorem pdeg_eq_pdeg_add {I a : Mon dep} {Q : Alg K dep} (ha : a ∈ ((field42 p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, pdeg p b = pdeg p a + pdeg p I := by
  rw [Q.as_sum, map_sum, coeff_sum] at ha
  obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp (support_sum ha)
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (field_dep_monomial_mem l b _ I a hab).symm

end CoreLib.JetTheory.Jet.NSEq13
